"""Symbolically execute a received packet append and one ordinary dequeue iteration."""

from image import require
from page import PageCPU


class QueueCPU(PageCPU):
    def __init__(self, image, solver):
        super().__init__(image, solver)
        self.task = self.base("current_task", 0x1800000)

    def step(self, pc):
        op = self.img.at(pc)
        if op.mnemonic == "mrs" and op.op_str == "x1, sp_el0":
            # The guest ABI keeps the current task pointer in SP_EL0.
            self.put("x1", self.task)
            self.start(pc + 4)
            self.steps += 1
            return
        super().step(pc)

    def ordinary_call(self, pc, name, args, result):
        self.to(pc)
        self.step(pc)
        self.check(self.reg("pc") == self.img.symbol(name), self.reg("x30") == pc + 4,
                   *(self.reg(f"x{i}") == arg for i, arg in enumerate(args)))
        # ABI abstraction with a caller-clobbering return. The caller's queue
        # objects, unrelated registers and saved iterator pointer remain valid.
        self.skip(pc + 4, result)


def enqueue(image, solver, shape):
    k = QueueCPU(image, solver)
    pkt = k.base("packet", 0x3000000)
    sock = k.base("connected_socket", 0x2000000)
    rx = k.base("receive_state", 0x4000000)
    head = rx + 0x38
    empty = shape == "empty"
    first = head if empty else k.base("existing_first", 0x6000000)
    previous = first if shape in ("empty", "one") else k.base("previous_tail", 0x5000000)
    size = k.word("packet_length", 128, 32)
    credit = k.word("previous_queue_bytes", 0 if empty else 200, 32)
    k.unsigned(size, 1, (1 << 32) - 1)
    k.domain.append(k.a.bvule(credit, ~size))
    if empty:
        k.domain.append(credit == 0)
    k.seed(pkt + 0x18, 4, size)
    k.seed(sock + 0x488, 8, rx)
    k.region(pkt + 0x70, 8)
    k.region(pkt + 0x50, 16)
    k.seed(rx + 0x30, 4, credit)
    k.seed(head, 8, first)
    k.seed(head + 8, 8, previous)
    k.seed(previous, 8, head if not empty else first)
    k.put("x19", pkt)
    k.put("x20", sock)
    k.start(0x6FAA10)
    k.to(0x6FAA1C)
    k.check(k.reg("x22") == rx, k.at(pkt + 0x70, 4) == size, k.at(pkt + 0x74, 4) == 0)
    # Resume after acquiring the receive lock; queue premises are for this cut.
    k.start(0x6FAA50)
    k.ordinary_call(0x6FAA78, "__list_add_valid", [pkt + 0x50, previous, head], 1)
    k.to(0x6FAA90)
    k.check(k.at(rx + 0x30, 4) == credit + size, k.at(head + 8, 8) == pkt + 0x50,
            k.at(previous, 8) == pkt + 0x50, k.at(pkt + 0x50, 8) == head,
            k.at(pkt + 0x58, 8) == previous,
            k.at(head, 8) == (pkt + 0x50 if empty else first))
    k.finish()
    return {"queue_shape": shape, "instructions": k.steps}



def entry(image, solver):
    k = QueueCPU(image, solver)
    sock = k.base("socket", 0x2000000)
    rx = k.base("state", 0x4000000)
    node = k.base("head_link", 0x5000050)
    msg = k.base("message", 0x6000000)
    demand = k.word("requested_count", 37)
    lr = k.base("caller_pc", 0x7010000)
    k.unsigned(demand, 1, 0x7fffffff)
    k.domain.append(node != rx + 0x38)
    k.seed(sock + 0x488, 8, rx)
    k.seed(rx + 0x38, 8, node)
    k.seed(rx + 0x18, 4, 0)
    k.seed(k.task + 0x10, 4, k.word("initial_task_preempt_count", 1, 32))
    k.seed(0x896D90, 8, k.word("guard", 93))
    for name, value in {"x0": sock, "x1": msg, "x2": demand, "x3": 0, "x30": lr}.items():
        k.put(name, value)
    k.start(image.symbol("virtio_transport_stream_dequeue"))
    k.to(0x6FABDC)
    frame = k.stack - 0xa0
    k.check(k.reg("x29") == frame, k.reg("x21") == demand, k.reg("x23") == lr,
            k.reg("x24") == rx + 0x38, k.reg("x26") == 0, k.reg("x27") == rx + 0x18,
            k.reg("x28") == rx, k.at(frame + 0x68, 8) == msg + 0x10, k.at(rx + 0x18, 4) == 1)
    k.finish()
    return k.steps


def positive_return(image, solver):
    k = QueueCPU(image, solver)
    rx = k.base("state", 0x4000000)
    sock = k.base("socket", 0x2000000)
    count = k.word("bytes_copied", 22)
    link = k.base("saved_caller", 0x7300000)
    guard = k.word("equal_stack_guard", 92)
    k.unsigned(count, 1, 0x7fffffff)
    for offset in range(0, 0x60, 8):
        k.seed(k.stack + offset, 8, link if offset == 8 else k.word(f"saved_register_{offset}", offset + 1))
    k.seed(k.stack + 0x98, 8, guard)
    k.seed(0x896D90, 8, guard)
    k.seed(k.stack + 0x60, 8, sock)
    k.seed(rx + 0x18, 4, 1)
    for name, value in {"x23": link, "x26": count, "x28": rx, "x29": k.stack}.items():
        k.put(name, value)
    k.start(0x6FACE0)
    k.ordinary_call(0x6FAD00, "__local_bh_enable_ip", [link, 0x200], 0)
    k.ordinary_call(0x6FAD2C, "virtio_transport_send_pkt_info", [sock, k.stack + 0x70],
                    k.word("ignored_credit_return", 0))
    k.to(0x6FAD64)
    k.step(0x6FAD64)
    k.check(k.reg("pc") == link, k.reg("x0") == count, k.reg("sp") == k.stack + 0xa0,
            k.at(rx + 0x18, 4) == 0)
    k.finish()
    return k.steps


def dequeue(image, solver, relation, singleton):
    k = QueueCPU(image, solver)
    rx = k.base("receive_state", 0x4000000)
    pkt = k.base("first_packet", 0x3000000)
    data = k.base("first_packet_data", 0x5000000)
    iterator = k.base("message_iterator", 0x6000000)
    resume = k.base("bottom_half_cookie", 0x6900000)
    sentinel = rx + 0x38
    node = pkt + 0x50
    following = sentinel if singleton else k.base("next_packet_link", 0x7000000)
    length = k.word("packet_length", {"less": 13, "equal": 21, "more": 30}[relation], 32)
    offset = k.word("packet_offset", 5, 32)
    limit = k.word("read_size", 19)
    done = k.word("bytes_previously_copied", 3)
    credit = k.word("queue_byte_counter", 128, 32)
    forwarded = k.word("forwarded_counter", 233, 32)
    k.unsigned(limit, 1, 0x7fffffff)
    k.domain.extend([k.a.bvult(done, limit), k.a.bvult(offset, length),
                     k.a.bvuge(credit, length), k.a.bvule(data, ~k.a.zx(32, length))])
    if not singleton:
        k.domain.append(following != sentinel)
    packet_remaining = k.a.zx(32, length - offset)
    requested_remaining = limit - done
    rel = {"less": k.a.bvult, "equal": lambda x, y: x == y, "more": k.a.bvugt}
    k.domain.append(rel[relation](packet_remaining, requested_remaining))
    chunk = k.a.ite(k.a.bvule(packet_remaining, requested_remaining), packet_remaining, requested_remaining)
    new_offset = offset + k.a.extract(31, 0, chunk)
    k.seed(sentinel, 8, node)
    k.seed(node, 8, following)
    k.seed(node + 8, 8, sentinel)
    k.seed(following + 8, 8, node)
    k.seed(pkt + 0x68, 8, data)
    k.seed(pkt + 0x70, 4, length)
    k.seed(pkt + 0x74, 4, offset)
    k.seed(rx + 0x2c, 4, forwarded)
    k.seed(rx + 0x30, 4, credit)
    k.seed(rx + 0x18, 4, 1)
    k.seed(k.task + 0x10, 4, k.word("ordinary_task_preempt_count", 0, 32))
    k.seed(k.stack + 0x68, 8, iterator)
    for name, value in {"x21": limit, "x23": resume, "x24": sentinel, "x26": done,
                        "x27": rx + 0x18, "x28": rx, "x29": k.stack}.items():
        k.put(name, value)
    k.start(0x6FABDC)
    k.ordinary_call(0x6FAC08, "__local_bh_enable_ip", [resume, 0x200], 0)
    k.ordinary_call(0x6FAC24, "_copy_to_iter", [data + k.a.zx(32, offset), chunk, iterator], chunk)
    # The copy contract moves this exact slice into the iterator and advances
    # it. An uncontended reacquisition follows, with no competing head read.
    k.to(0x6FAC64)
    k.check(k.at(rx + 0x18, 4) == 1)
    k.to(0x6FABC8 if relation == "more" else 0x6FAC7C)
    k.check(k.at(pkt + 0x74, 4) == new_offset, k.reg("x26") == done + chunk)
    if relation == "more":
        k.to(0x6FACE0)
        k.check(k.at(sentinel, 8) == node, k.at(rx + 0x30, 4) == credit,
                k.a.bvult(new_offset, length), k.reg("x26") == limit)
        next_cut = "read_demand_filled_head_retained"
    else:
        k.ordinary_call(0x6FAC98, "__list_del_entry_valid", [node], 1)
        k.to(0x6FACB0)
        k.check(new_offset == length, k.at(sentinel, 8) == following, k.at(following + 8, 8) == sentinel,
                k.at(rx + 0x30, 4) == credit - length, k.at(rx + 0x2c, 4) == forwarded + length)
        k.ordinary_call(0x6FACC8, "kfree", [data], 0)
        k.ordinary_call(0x6FACD0, "kfree", [pkt], 0)
        if relation == "less" and not singleton:
            k.to(0x6FABDC)
            next_cut = "next_queued_head"
        else:
            k.to(0x6FACE0)
            next_cut = "queue_empty" if relation == "less" else "read_demand_filled_head_removed"
        k.check(k.at(sentinel, 8) == following, k.reg("x26") == done + chunk)
    k.finish()
    return {"packet_residual_compared_to_requested_residual": relation, "singleton": singleton,
            "instructions": k.steps, "next": next_cut}
