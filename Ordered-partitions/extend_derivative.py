"""Certify the renewal derivative on [17/2, 9] using 500 rational intervals."""

from fractions import Fraction

from derivative_cert import lower_exp, positive


def verify():
    counts = {10: 0, 11: 0}
    for millistep in range(8500, 9000):
        left = Fraction(millistep, 1000)
        right = Fraction(millistep + 1, 1000)
        bound = lower_exp(left)
        for position in counts:
            if positive(left, right, position, bound):
                counts[position] += 1
                break
        else:
            raise ArithmeticError(f"No boundary certificate on [{left}, {right}]")
    return counts


if __name__ == "__main__":
    print(verify())
