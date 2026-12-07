"""Check the v6 staged supervisor's source-level calls and by-pointer ctypes ABI."""
import ast
import ctypes
import inspect
import textwrap

from checkpoint_observer import JoinedFrameObserver, ReceiptPublication
from native_closed_stage import NativeClosedStage, State
from staged_dispatch import StagedDispatch


def method(function):
    return ast.parse(textwrap.dedent(inspect.getsource(function))).body[0]


def same_statements(actual, expected):
    return ast.dump(ast.Module(body=actual,type_ignores=[])) == ast.dump(ast.parse(textwrap.dedent(expected)))


class NativeMode(ast.NodeTransformer):
    # These three choices are established by the v6 constructor and launcher.
    choices = {"self.native_stage is not None":True, "not self.read_after_close":False,
               "self.read_after_close":True, "self.receipt is not None":True}

    def __init__(self,completion_only=False):
        self.choices = {**self.choices, "self.completion_only":completion_only}

    def visit_If(self, node):
        node = self.generic_visit(node)
        choice = self.choices.get(ast.unparse(node.test))
        if choice is None:
            return node
        return node.body if choice else node.orelse

    def visit_IfExp(self, node):
        node = self.generic_visit(node)
        choice = self.choices.get(ast.unparse(node.test))
        if choice is None:
            return node
        return node.body if choice else node.orelse


WRAPPERS = {
    "publish_complete": """
        if self.library.stage_write(fd,self.pointer) != 0:
            raise ValueError("short or failed staged publication")
    """,
    "read": """
        if self.library.stage_read(fd,self.pointer) != 0:
            raise ValueError("incomplete or oversized closed decoder pipe")
    """,
    "forbidden": """
        return self.library.stage_forbidden(self.pointer,bit[0])
    """,
    "publish": """
        if self.library.stage_write(fd,self.pointer) != 0:
            raise ValueError("short or failed staged publication")
        return self.state.used
    """,
}
DISPATCH = """
    if not self.wait_for_closed_source():
        return
    self.native_stage.read(self.raw_source.fileno())
    self.events["buffered_ns"] = time.monotonic_ns()
    bit = self.wait_for_receipt()
    if bit is None:
        return
    forbidden = self.native_stage.forbidden(bit)
    if forbidden:
        raise ValueError("positive staged bytes require a positive receipt")
    if self.sender_observer is not None:
        if not self.sender_observer.confirm_sender(bit,self.receipt_deadline,self.cancel):
            return
        self.events["sender_confirmed_ns"] = time.monotonic_ns()
    self.events["begin_ns"] = time.monotonic_ns()
    self.events["bytes"] = self.native_stage.publish(self.public.writer.fileno())
    self.events["end_ns"] = time.monotonic_ns()
"""


def check_sources(wrappers, dispatch):
    for name,expected in WRAPPERS.items():
        if not same_statements(wrappers[name].body,expected):
            raise ValueError(f"different native stage {name} argument, status or width access")
    from copy import deepcopy
    for completion_only in (False,True):
        path = NativeMode(completion_only).visit(deepcopy(dispatch))
        expected = DISPATCH
        if completion_only:
            expected = expected.replace('self.events["bytes"] = self.native_stage.publish(self.public.writer.fileno())',
                                        'self.native_stage.publish_complete(self.public.writer.fileno())\n    self.events["native_write_completed"] = True')
        if len(path.body)!=1 or not isinstance(path.body[0],ast.Try) or not same_statements(path.body[0].body,expected):
            raise ValueError("different native stage publication path")


def check_receiver_fields(function, allowed):
    # Check every receiver use in the helper's v6 body. Passing the receiver
    # itself to a new helper would otherwise escape the field review.
    tree=NativeMode().visit(method(function))
    parents={child:node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}
    for node in ast.walk(tree):
        if isinstance(node,ast.Name) and node.id=="self":
            parent=parents[node]
            if not isinstance(parent,ast.Attribute) or parent.value is not node or parent.attr not in allowed:
                raise ValueError(f"different state access in {function.__qualname__}")
            if parent.attr=="raw_source":
                attr=parents[parent]
                call=parents.get(attr)
                if (not isinstance(attr,ast.Attribute) or attr.attr!="fileno"
                        or not isinstance(call,ast.Call) or call.func is not attr or call.args or call.keywords):
                    raise ValueError("closed-source helper accesses payload before native read")


def check_source():
    check_sources({name:method(getattr(NativeClosedStage,name)) for name in WRAPPERS},
                  method(StagedDispatch.publish))
    for function,fields in (
        (StagedDispatch.wait_for_closed_source,{"cancel_read","events","raw_source","receipt_deadline"}),
        (StagedDispatch.wait_for_receipt,{"cancel","cancel_read","checked_receipt","events","receipt",
                                         "receipt_deadline","receipt_poller","receipt_timer","target"}),
        (StagedDispatch.checked_receipt,{"events"}),
        (JoinedFrameObserver.confirm_sender,{"sender_ready","sender_ok","authorized"}),
        (ReceiptPublication.sample_visible,{"_condition","_message","delay_ns"}),
    ):
        check_receiver_fields(function,fields)


def check_types(stage):
    p = ctypes.POINTER(State)
    library = stage.library
    if (ctypes.sizeof(ctypes.c_int),ctypes.sizeof(ctypes.c_uint),ctypes.sizeof(p)) != (4,4,8):
        raise ValueError("different x86-64 native stage word widths")
    expected = ((library.stage_read,[ctypes.c_int,p]),(library.stage_forbidden,[p,ctypes.c_uint]),
                (library.stage_write,[ctypes.c_int,p]))
    if (type(stage.pointer) is not p or type(stage.state) is not State or ctypes.addressof(stage.pointer.contents)!=ctypes.addressof(stage.state)
            or any(fun.argtypes!=args or fun.restype is not ctypes.c_int or fun.errcheck is not None
                   for fun,args in expected)):
        raise ValueError("different ctypes stage signature, state pointer or return conversion")


if __name__ == "__main__":
    check_source()
    check_types(NativeClosedStage())
    print("native stage ABI: (fd, pointer), (pointer, receipt), (fd, pointer); three signed-int statuses")
