# A nominated returned response read from the serial V2 capture

The projector first verifies the stopped serial capture shape against the
independently supplied enrollment and profile. It accepts the last committed
upstream response receive when it matches the exact independently authorized
request. The observation keeps the original global callback ordinal. A cut
with an outstanding callback or a competing terminal callback cannot supply
this return. [Projector](project.py) · [Stopped capture projection](../padded-native-v2-serial-stop-projection/verify.py)

The original frame cursor reconstructs the header or payload ticket through
the preceding socket rows. The independently supplied model frame must match
the retained prefix and exact returned slice. The result includes the original
demand, frame cut, cursor advance and EOF distinction. A complete payload at
this cut still has zero bytes forwarded.
[Original receive successor](../padded-native-stop-successor/README.md)

The native timing fields carry the exact recorded wrapper-before and
wrapper-after samples and the lower sealing sample. The output field
`entry_ns` is that recorded lower bracket for the wrapper operation. It
does not establish a kernel entry instant. The geometry and timing derive
from one committed call and introduce no pending observation. Signature
verification, scope of the independent return authorization, and the
deployment law for these rows require the corresponding trusted evidence.
[Independent stopped review](../padded-native-v2-serial-qualification/qualify.py)

The local tests derive serial shapes from retained archived socket data.
They cover the first header, a short payload, the last payload, derived EOF,
and refusal of mismatched authorization, timing, frame, or callback.
The derived fixtures provide no signed serial deployment evidence.

```sh
python3.11 -B -m unittest discover -s proof/padded-native-v2-serial-return-source
```
