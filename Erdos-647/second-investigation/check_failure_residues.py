"""Count barrier witnesses by residue over the upper half of [1, limit]."""

import argparse
from array import array
from collections import Counter
from fractions import Fraction
from statistics import median


def main(limit, modulus):
    divisors = array('I', [0]) * (limit + 1)
    for divisor in range(1, limit + 1):
        for number in range(divisor, limit + 1, divisor):
            divisors[number] += 1

    lower = limit // 2 + 1
    totals = [0] * modulus
    changes = [array('i', [0]) * (limit - lower + 2) for _ in range(2)]
    for m in range(1, limit):
        first = max(lower, m + 1)
        last = min(limit, m + divisors[m] - 3)
        if last < first:
            continue
        totals[m % modulus] += last - first + 1
        changes[m % 2][first - lower] += 1
        changes[m % 2][last - lower + 1] -= 1

    # Check the interval endpoints against the original inequality at three centers.
    for n in (lower, (lower + limit) // 2, limit):
        direct = Counter(m % 2 for m in range(1,n) if m + divisors[m] > n + 2)
        for parity in (0, 1):
            assert direct[parity] == sum(changes[parity][:n - lower + 1])

    multiplicities = Counter(i * j % modulus for i in range(modulus) for j in range(modulus))
    total = sum(totals)
    print(f'Centers {lower} through {limit}; {total} failed tests in total.')
    print('residue   observed share   predicted limiting share')
    for residue, count in enumerate(totals):
        predicted = Fraction(multiplicities[residue], modulus * modulus)
        print(f'{residue:>7}   {count / total:>14.5f}   {str(predicted):>24}')

    even = odd = 0
    individual = []
    for i in range(limit - lower + 1):
        even += changes[0][i]
        odd += changes[1][i]
        if even + odd:
            individual.append(even / (even + odd))
    print(f'Median share of even antecedents per center with a failure: {median(individual):.5f}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, nargs='?', default=1000000)
    parser.add_argument('modulus', type=int, nargs='?', default=6)
    args = parser.parse_args()
    if args.limit < 32 or args.modulus < 1:
        parser.error('The limit must be at least 32 and the modulus positive.')
    main(args.limit, args.modulus)
