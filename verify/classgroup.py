"""Claims C1, C3, C4 in pure Python 3 (no packages).

C1  D = 4*a6 + 1 and every listed point satisfies y^2 + y = x^3 + a6.
C3  Each point (x, y) = (m/d^2, n/d^3) gives a primitive form (m, B, (B^2-D)/(4m)) of
    discriminant D, where gcd(m, d) = 1 and B is the odd integer, unique mod 2m, with
    B*d^3 = 2n + d^3 (mod m) if m is odd, and B*d^3 = 2n + d^3 (mod 2m) if m is even (then d is odd);
    its class has order exactly 3.
    (For an integral point this is the form (x, 2y+1, x^2).)
C4  Nine of these classes generate a subgroup of order 3^9 = 19683.
"""
import json, math, sys
from fractions import Fraction

def req(cond, msg):
    """Explicit check (not `assert`): fails with exit code 1 even under `python -O`."""
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)

if not __debug__:
    print("FAIL: refusing to run under python -O")
    sys.exit(1)


J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "data/curve_8904.json"))["entry"]
a1, a2, a3, a4, a6 = map(int, J["ainvs"])
req((a1, a2, a3, a4) == (0, 0, 1, 0), '(a1, a2, a3, a4) == (0, 0, 1, 0)')
D = 4 * a6 + 1
pts = [(Fraction(x), Fraction(y)) for x, y in J["points"]]

# C1
req(D == -12917472494591949020215776961742617367, 'D == -12917472494591949020215776961742617367')
for x, y in pts:
    req(y * y + y == x ** 3 + a6, 'y * y + y == x ** 3 + a6')
print("C1 PASS: D = 4*a6+1 =", D, "and all", len(pts), "points lie on the curve")

def reduce(f):
    a, b, c = f
    while True:
        if not (-a < b <= a):
            r = b % (2 * a)
            if r > a:
                r -= 2 * a
            b = r
            c = (b * b - D) // (4 * a)
        if a > c:
            a, b, c = c, -b, a
            continue
        if a == c and b < 0:
            b = -b
        return (a, b, c)

def xgcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, a, b = a // b, b, a % b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0

def compose(f, g):
    # Dirichlet composition (Cohen, A Course in Computational Algebraic Number Theory, Alg. 5.4.7)
    (a1, b1, c1), (a2, b2, c2) = f, g
    if a1 > a2:
        a1, b1, c1, a2, b2, c2 = a2, b2, c2, a1, b1, c1
    s = (b1 + b2) // 2
    n = b2 - s
    if a2 % a1 == 0:
        y1, d = 0, a1
    else:
        d, u, _ = xgcd(a2, a1)
        y1 = u
    if s % d == 0:
        y2, x2, d1 = -1, 0, d
    else:
        d1, x2, y2 = xgcd(s, d)
        y2 = -y2
    v1, v2 = a1 // d1, a2 // d1
    r = (y1 * y2 * n - x2 * c2) % v1
    b3 = b2 + 2 * v2 * r
    a3 = v1 * v2
    c3 = (c2 * d1 + r * (b2 + v2 * r)) // v1
    req(b3 * b3 - 4 * a3 * c3 == D, 'b3 * b3 - 4 * a3 * c3 == D')
    return reduce((a3, b3, c3))

one = reduce((1, 1, (1 - D) // 4))

# C3
G = []
def form(x, y):
    d = math.isqrt(x.denominator)
    req(d * d == x.denominator and y.denominator == d ** 3, 'd * d == x.denominator and y.denominator == d ** 3')
    m, t = x.numerator, (2 * y + 1) * d ** 3          # t = (2y+1) d^3 is an integer
    req(m > 0 and math.gcd(m, d) == 1 and t.denominator == 1, 'm > 0 and math.gcd(m, d) == 1 and t.denominator == 1')
    # m even: d is odd, d^3 is a unit mod 2m, and B = (2n + d^3) * d^-3 mod 2m.
    # m odd: B is the odd one of the two lifts to [0, 2m) of (2n + d^3) * d^-3 mod m.
    if m % 2 == 0:
        B = int(t) * pow(d ** 3, -1, 2 * m) % (2 * m)
    else:
        B = int(t) * pow(d ** 3, -1, m) % m
        B += m * (B % 2 == 0)
    req(B % 2 == 1 and (B * B - D) % (4 * m) == 0, 'B % 2 == 1 and (B * B - D) % (4 * m) == 0')
    return (m, B, (B * B - D) // (4 * m))

for x, y in pts:
    f = form(x, y)
    req(f[1] ** 2 - 4 * f[0] * f[2] == D, 'f[1] ** 2 - 4 * f[0] * f[2] == D')
    req(math.gcd(math.gcd(f[0], f[1]), f[2]) == 1, 'math.gcd(math.gcd(f[0], f[1]), f[2]) == 1')
    g = reduce(f)
    req(g != one and compose(compose(g, g), g) == one, 'g != one and compose(compose(g, g), g) == one')
    G.append(g)
print("C3 PASS: all", len(G), "forms are primitive of discriminant D with class of order exactly 3")

# C4: grow the subgroup one generator at a time; a generator is kept only if it is new.
H, basis = {one}, []
for g in G:
    if g in H:
        continue
    g2 = compose(g, g)
    H = {k for h in H for k in (h, compose(h, g), compose(h, g2))}
    basis.append(g)
req(len(basis) == 9 and len(H) == 3 ** 9, 'len(basis) == 9 and len(H) == 3 ** 9')
print("C4 PASS: 9 of the classes generate a subgroup of order", len(H), "= 3^9")
