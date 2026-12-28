"""Conservative unescaped names for standalone native declarations."""

# Rust patterns can resolve to variants imported by the standard prelude.
# Exclude contextual names across supported editions when in doubt.
RESERVED = {
    "c": frozenset("""auto break case char const continue default do double else enum extern float for goto if inline int
long register restrict return short signed sizeof static struct switch typedef union unsigned void
volatile while _Alignas _Alignof _Atomic _Bool _Complex _Generic _Imaginary _Noreturn
_Static_assert _Thread_local""".split()),
    "cpp": frozenset("""alignas alignof and and_eq asm auto bitand bitor bool break case catch char char16_t char32_t class
compl const constexpr const_cast continue decltype default delete do double dynamic_cast else enum
explicit export extern false float for friend goto if inline int long mutable namespace new
noexcept not not_eq nullptr operator or or_eq private protected public register reinterpret_cast
return short signed sizeof static static_assert static_cast struct switch template this
thread_local throw true try typedef typeid typename union unsigned using virtual void volatile
wchar_t while xor xor_eq""".split()),
    "java": frozenset("""abstract assert boolean break byte case catch char class const continue default do double else enum
extends final finally float for goto if implements import instanceof int interface long native new
package private protected public return short static strictfp super switch synchronized this throw
throws transient try void volatile while true false null _ record sealed permits yield var""".split()),
    "rust": frozenset("""as break const continue crate else enum extern false fn for if impl in let loop match mod move mut
pub ref return self Self static struct super trait true type unsafe use where while async await dyn
abstract become box do final gen macro override priv try typeof unsized virtual yield _ None Some
Ok Err""".split()),
}


class UnsupportedBinding(ValueError):
    """A name requires semantics outside our standalone declaration grammar."""


def check_names(lang, function, names):
    for name in (function, *names):
        if name in RESERVED[lang]:
            raise UnsupportedBinding(f"Unsupported {lang} binding {name!r}. Use a fresh non-reserved name.")
    if lang != "java" and function == "main":
        raise UnsupportedBinding("Entry points need separate calling and return rules.")
