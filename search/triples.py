"""Search primitive triples for smaller N. Requires Python >= 3.9 and sympy."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, lcm

from sympy import divisors, primerange

LIMIT = 523091811282223396869343721638232937860429880070403784704
BOUND = LIMIT.bit_length() - 1
PRIMES = tuple(primerange(3, 101))


def odd(x):
    return x // (x & -x)


@lru_cache(None)
def factors(m):
    return tuple(map(int, divisors(m)))


def candidate(a, b, c):
    A, B, C = 2**a, 2**b, 2**c
    v = lcm((A-1)//gcd(A-1, B-1), (C-1)//gcd(C-1, B+1))
    u, w = (B-1)*v//(A-1), (B+1)*v//(C-1)
    X = (A*u, B*v, C*w)
    N = max(X)
    if N > LIMIT or len(set(X)) < 3:
        return 'size or repetition'
    Z = {(B-1)*v, (B+1)*v}
    top = min(u, v, w)
    low = 1
    for x in X:
        for y in X:
            if y > x and y % (y-x) == 0:
                low = max(low, y-x+1)
        m = odd(x)
        # Every odd divisor d >= t forces x-d, and x+d if in range.
        for d in [m] + [m//p for p in PRIMES if m % p == 0]:
            if x-d not in Z or (x+d <= N and x+d not in Z):
                low = max(low, d+1)
    if low > top:
        return 'necessary conditions'
    forbidden = []
    for x in X:
        m = odd(x)
        for q in factors(m):
            d = q
            while d <= q*(x//m):
                for y in (x-d, x+d):
                    if 1 <= y <= N and y not in Z:
                        # Odd neighbour is forbidden for 1..d. Even neighbour
                        # lies in F and is adjacent exactly for odd(y)<t<=d.
                        start = 1 if y % 2 else odd(y)+1
                        if start <= d:
                            forbidden.append((start, d))
                d *= 2
    allowed = []
    for start, end in sorted(forbidden):
        if start > top:
            break
        if start > low:
            allowed.append((low, start-1))
        low = max(low, end+1)
    if low <= top:
        allowed.append((low, top))
    if allowed:
        print((a, b, c), 'N =', N, 'threshold intervals =', allowed)
        return 'success'
    return 'remaining neighbours'


if __name__ == '__main__':
    counts = Counter(candidate(*abc) for abc in product(range(1, BOUND+1), repeat=3))
    print('Ordered triples examined:', sum(counts.values()))
    for key in sorted(counts):
        print(key, counts[key])
