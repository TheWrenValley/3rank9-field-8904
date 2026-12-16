"""Claim C2 in pure Python 3 (no packages): D is a fundamental discriminant.

|D| = 509 * 953 * 82206373673 * 323937608518426412227, four distinct primes, and D = 1 mod 4.
Primes below 10^12 are proved by trial division; larger ones by Pratt (Lucas n-1) certificates:
n is prime if some a has a^(n-1) = 1 and a^((n-1)/q) != 1 (mod n) for every prime q dividing n-1.
"""
import json, math, sys

def req(cond, msg):
    """Explicit check (not `assert`): fails with exit code 1 even under `python -O`."""
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)

if not __debug__:
    print("FAIL: refusing to run under python -O")
    sys.exit(1)


D = -12917472494591949020215776961742617367
# Cross-check against the data file: D must equal 4*a6 + 1 for the curve in data/.
_J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "data/curve_8904.json"))["entry"]
req(4 * int(_J["ainvs"][4]) + 1 == D, "D == 4*a6 + 1 for data/curve_8904.json")
PS = [509, 953, 82206373673, 323937608518426412227]
# Each certificate: n -> (witness a, prime factors of n-1)
CERT = {
    323937608518426412227: (2, [2, 3, 19, 2841557969459880809]),
    2841557969459880809: (3, [2, 6287, 56496698931523]),
    56496698931523: (3, [2, 3, 17, 23, 491, 49047127]),
}

def trial(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True

def prime(n):
    if n < 10 ** 12:
        return trial(n)
    a, qs = CERT[n]
    m = n - 1
    for q in qs:                       # qs must be exactly the primes dividing n-1
        req(prime(q) and m % q == 0, 'prime(q) and m % q == 0')
        while m % q == 0:
            m //= q
    req(m == 1, 'm == 1')
    return pow(a, n - 1, n) == 1 and all(pow(a, (n - 1) // q, n) != 1 for q in qs)

req(math.prod(PS) == -D and len(set(PS)) == 4 and D % 4 == 1, 'math.prod(PS) == -D and len(set(PS)) == 4 and D % 4 == 1')
req(all(prime(p) for p in PS), 'all(prime(p) for p in PS)')
print("C2 PASS: |D| is a product of 4 distinct primes and D = 1 mod 4, so D is fundamental")
