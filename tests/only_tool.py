"""For tests of an outside tool: AnyProof's own method answers nothing, so that the tool is the one that is asked."""
import contextlib
import os
from unittest import mock

from ap.engine import universal


@contextlib.contextmanager
def only_tool():
    def left(text, lang, name, *more, **options):
        return {"function": name, "status": "unsupported", "reason": "left to the tool by this test"}
    with mock.patch.object(universal, "check", left), mock.patch.dict(os.environ, {"ANYPROOF_FUNCTION_JOBS": "1"}):
        yield
