import helpers

# ensures: result == 4 * x
def quad(x: int) -> int:
    return helpers.double(helpers.double(x))
