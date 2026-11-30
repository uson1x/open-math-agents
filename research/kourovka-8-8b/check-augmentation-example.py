"""Exact radius-three certificate for the augmentation lattice over P^1(F_3623)."""

from itertools import product
from math import isqrt

P = 3623
X = range(P + 1)  # P represents infinity.
A = (5, 0, 0, 2174)
B = (2593, 1035, 419, 3209)
C = (1995, 1364, 2827, 184)
PAIR = (155, 2993)
IDENTITY = (1, 0, 0, 1)


def mul(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return ((a*e+b*g) % P, (a*f+b*h) % P, (c*e+d*g) % P, (c*f+d*h) % P)


def inv(m):
    a, b, c, d = m
    return d, -b % P, -c % P, a


def act(m, x):
    a, b, c, d = m
    u, v = (a, c) if x == P else (a*x+b, c*x+d)
    return u * pow(v, -1, P) % P if v % P else P


def affine_word(word):
    """Evaluate in Z^X semidirect PSL2 using signed letters 1,2,3."""
    shifts = [0] * len(X)
    g = IDENTITY
    for letter in word:
        h = (A, B, C)[abs(letter)-1]
        after = mul(g, h if letter > 0 else inv(h))
        if abs(letter) == 3:
            prefix, sign = (g, 1) if letter > 0 else (after, -1)
            shifts[act(prefix, PAIR[0])] += sign
            shifts[act(prefix, PAIR[1])] -= sign
        g = after
    return shifts, g


def verify_word(word):
    shifts, g = affine_word(word)
    permutation = [act(g, x) for x in X]
    fixed = [x for x in X if permutation[x] == x]
    assert len(fixed) == 2, word
    # Integrate b(gx) - b(x) = shifts(gx) along each cycle.
    b = [None] * len(X)
    for start in X:
        if b[start] is not None:
            continue
        b[start] = 0
        x = start
        while True:
            y = permutation[x]
            value = b[x] + shifts[y]
            if y == start:
                assert value == 0, word
                break
            assert b[y] is None
            b[y], x = value, y
    b[fixed[0]] -= sum(b)
    assert sum(b) == 0
    assert all(b[y] - b[x] == shifts[y] for x, y in enumerate(permutation)), word
    # Form a determinant-one eigenbasis and verify g = s a^n s^(-1) in SL2.
    x, y = fixed
    u, v = (1, 0) if x == P else (x, 1)
    r, s = (1, 0) if y == P else (y, 1)
    scale = pow(u*s - v*r, -1, P)
    change = (u, r*scale % P, v, s*scale % P)
    eigenvalue = g[0] if x == P else (g[2]*x + g[3]) % P
    exponent = LOG[eigenvalue]
    diagonal = (pow(5, exponent, P), 0, 0, pow(2174, exponent, P))
    assert (change[0]*change[3] - change[1]*change[2]) % P == 1
    assert mul(change, mul(diagonal, inv(change))) == g, word


LOG = {pow(5, n, P): n for n in range(P-1)}


def main():
    half = (P-1)//2
    for n in (P, half):
        assert all(n % d for d in range(2, isqrt(n)+1))
    assert pow(5, 2, P) != 1 and pow(5, half, P) != 1
    for a, b, c, d in (A, B, C):
        assert (a*d-b*c) % P == 1
    assert (B[0]+B[3]-A[0]-A[3]) % P == 0
    assert mul(B, mul(A, inv(B))) == C
    assert all(act(B, x) != x for x in (0, P))
    counts = []
    for length in (1, 2, 3):
        count = 0
        for word in product((1, -1, 2, -2, 3, -3), repeat=length):
            if all(x != -y for x, y in zip(word, word[1:])):
                verify_word(word)
                count += 1
        counts.append(count)
    assert counts == [6, 30, 150]
    shifts, g = affine_word((3, 2, -1, -2))
    assert g == IDENTITY
    assert shifts == [int(x == PAIR[0])-int(x == PAIR[1]) for x in X]
    print("Verified 6 + 30 + 150 words. The length-four witness is e_155 - e_2993.")


if __name__ == "__main__":
    main()
