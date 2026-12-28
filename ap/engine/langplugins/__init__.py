"""One module per language that is tested here and not proved. Each module defines LANGUAGE, an
instance of a subclass of ap.engine.langtest.Language. A module that fails to import is left
out: its language is then simply not offered."""
# whichever plug-in is asked for first, the registry is loaded before it: otherwise that language would be missing from it
from .. import langtest as _registry  # noqa: E402,F401
