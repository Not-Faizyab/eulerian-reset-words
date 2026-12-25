#!/usr/bin/env python3
"""Checks every formula, table and example of the paper by direct computation.

The program uses the numbering of the paper.  It needs only the Python standard library and takes a few seconds.
It is a test for small n and not a proof."""
from collections import deque
from math import gcd

def letters(n, g):                                   # equation (1)
    c = [(1 - y) % n for y in range(n)]; c[0] = 0
    d = [(1 - g - y) % n for y in range(n)]; d[(1 - g) % n] = 1
    return c, d

def reset_threshold(maps, n):                        # plain search through sets of states, no theory
    full = (1 << n) - 1; seen = {full}; level = [full]; steps = 0
    while level:
        if any(s & (s - 1) == 0 for s in level): return steps
        new = []
        for s in level:
            for f in maps:
                t = 0
                for y in range(n):
                    if s >> y & 1: t |= 1 << f[y]
                if t not in seen: seen.add(t); new.append(t)
        level = new; steps += 1
    return None

def eulerian(maps, n):
    if any(sum(f.count(y) for f in maps) != len(maps) for y in range(n)): return False
    for s in range(n):
        reach = {s}; stack = [s]
        while stack:
            y = stack.pop()
            for f in maps:
                if f[y] not in reach: reach.add(f[y]); stack.append(f[y])
        if len(reach) < n: return False
    return True

def value(n, m): return (n*n - 5)//2 if n == 2*m + 1 else 2*m*(n - 2 - m) + 2*n - 5

def game_step(n, g, bits, t, right):                 # the rules in Section 3.2
    q = g*(t//2) % n; r = (q + 1) % n; bits = list(bits)
    if right: bits[r] = bits[q]
    else: bits[q] = bits[r]
    return tuple(bits), (t + (1 if right else -1)) % (2*n)

def letter(t, right): return "c" if (t % 2 == 0) == right else "d"      # the table in Proposition 5

def admissible(lo, hi):
    for n in range(lo, hi + 1):
        for m in range(1, (n - 1)//2 + 1):
            if gcd(m, n) == 1: yield n, m, (-pow(m, -1, n)) % n

# Section 2.2: the two descriptions of M_n, the example n = 5
for n in range(5, 60, 2):
    c, d = letters(n, 2)
    assert c == [0 if y <= 1 else n + 1 - y for y in range(n)] and d == [1 if y == n - 1 else n - 1 - y for y in range(n)]
c, d = letters(5, 2); assert (c, d) == ([0, 0, 4, 3, 2], [4, 3, 2, 1, 1])
def word(m): return ("dd" + "cd"*m)*(m - 1) + "dd" + "cd"*(m - 1)
assert word(2) == "ddcdcd" + "ddcd"
path = [0]
for x in word(2): path.append((c if x == "c" else d)[path[-1]])
assert path == [0, 4, 1, 0, 4, 2, 2, 2, 2, 4, 1]
print("Section 2.2: definitions and example n = 5")

# Theorems 1 and 2, Corollary 3, Lemma 4, Table 1
for n, m, g in admissible(4, 13):
    assert reset_threshold(letters(n, g), n) == value(n, m)
for n, m, g in admissible(4, 60): assert eulerian(letters(n, g), n)
for n in range(4, 400):
    vals = [value(n, m) for m in range(1, (n - 2)//2 + 1) if gcd(m, n) == 1]
    assert vals == sorted(set(vals))                 # the first case grows with m
    best = max(value(n, m) for m in range(1, (n - 1)//2 + 1) if gcd(m, n) == 1)
    assert best == ((n*n - 5)//2 if n % 2 else (n*n - 6)//2 if n % 4 == 0 else (n*n - 10)//2)
table1 = {4: (1, 3, 5, 5), 5: (2, 2, 10, 10), 6: (1, 5, 13, 15), 7: (3, 2, 22, 22), 8: (3, 5, 29, 29), 9: (4, 2, 38, 38),
          10: (3, 3, 45, 47), 11: (5, 2, 58, 58), 12: (5, 7, 69, 69), 13: (6, 2, 82, 82)}
for n, row in table1.items():
    m = max(m for m in range(1, (n - 1)//2 + 1) if gcd(m, n) == 1)
    assert row == (m, (-pow(m, -1, n)) % n, value(n, m), (n*n - 5)//2)
print("Theorems 1 and 2 by plain search for n <= 13, Corollary 3, Lemma 4, Table 1")

# Section 2.4: c = beta omega_0, d = alpha omega_1
for n in range(5, 60, 2):
    c, d = letters(n, 2)
    assert c == [{1: 0}.get((1 - y) % n, (1 - y) % n) for y in range(n)] and d == [{0: 1}.get((-1 - y) % n, (-1 - y) % n) for y in range(n)]

# Proposition 5: every step of the game is the preimage under the letter in the table (all games of small length, all starts)
for n, m, g in admissible(4, 9):
    f = dict(zip("cd", letters(n, g)))
    for s in range(n):
        start = (tuple(int(q == s) for q in range(n)), 0); todo = deque([(start, frozenset([s]), 0)]); seen = {start}
        while todo:
            (bits, t), S, k = todo.popleft()
            eps = 1 if t % 2 == 0 else -1; q = g*(t//2) % n; p = q if eps == 1 else (q + 1) % n
            assert S == {y for y in range(n) if bits[(p + eps*y) % n]}               # equation (2)
            for right in (True, False):
                x = letter(t, right); new = game_step(n, g, bits, t, right)
                if new not in seen:
                    seen.add(new); todo.append((new, frozenset(y for y in range(n) if f[x][y] in S), k + 1))
print("Proposition 5: game and preimages agree in every position for n <= 9")

# Section 5: equations (4) and (5), properties (a)-(c), Lemma 8 against a search through all positions of the game
def dist(z, n): z %= 2*n; return min(z, 2*n - z)
def tables(n, m):
    x, y = [None]*n, [None]*n; x[n-1] = y[n-1] = 1
    F = lambda k, u: min(x[k] + dist(u, n), y[k] + dist(u - 1, n), x[k] + dist(u - 2*(m*k % n) - 1, n), y[k] + dist(u - 2*(m*k % n), n))
    for k in range(n - 2, 0, -1): x[k] = 1 + F(k + 1, 2*m + 1); y[k] = 1 + F(k + 1, 2*m + 2)
    return x, y, F
for n, m, g in admissible(4, 16):
    x, y, F = tables(n, m); need = {}; back = {}; todo = deque()
    for k in range(1, n):
        for b in range(n):
            bits = tuple(int((b - q) % n < k) for q in range(n)); R = -m*b % n; assert g*R % n == b
            L = (R + m*k) % n; assert g*L % n == (b - k) % n and L != R                                # Lemma 6
            for t in range(2*n):
                for right in (True, False):
                    nb, nt = game_step(n, g, bits, t, right); i = t//2; k2 = sum(nb)
                    if (i == R and right) or (i == L and not right): assert k2 == k + 1
                    elif i in (R, L): assert k2 == k - 1
                    else: assert nb == bits
                    if k2 == n: need[bits, t] = 1
                    elif k2: back.setdefault((nb, nt), []).append((bits, t))
    todo.extend(need)
    while todo:
        pos = todo.popleft()
        for old in back.get(pos, ()):
            if old not in need: need[old] = need[pos] + 1; todo.append(old)
    for (bits, t), steps in need.items():
        k = sum(bits); b = next(q for q in range(n) if bits[q] and not bits[(q + 1) % n]); u = (t + 2*m*b) % (2*n)
        assert steps == F(k, u)                                                                       # Lemma 8
    assert len(need) == (n - 1)*n*2*n
    for k in range(1, n):
        j = m*k % n; assert abs(x[k] - y[k]) <= 1
        assert (F(k, 0), F(k, 2*j + 1), F(k, 1), F(k, 2*j)) == (x[k], x[k], y[k], y[k])
        assert all(F(k, u) == F(k, 2*j + 1 - u) and abs(F(k, u) - F(k, u + 1)) <= 1 for u in range(2*n))
    assert min(x[1], y[1]) == value(n, m)                                                             # Corollary 9
print("Section 5: Lemmas 6 and 8, properties (a)-(c), Corollary 9 in every position for n <= 16")

# Section 6: equations (6) and (7), Lemma 10, Example 11, Lemma 12, the final sums
count = 0
for n, m, g in admissible(4, 150):
    x, y, F = tables(n, m); V = [None] + [min(x[k], y[k]) for k in range(1, n)]; count += 1
    assert V[1] == value(n, m) and V[n-1] == 1
    for k in range(1, n - 1):
        j = m*k % n; j = j - n if 2*j > n else j; a = lambda z: dist(z, n); X, Y = x[k+1], y[k+1]
        assert x[k] == 1 + min(X + a(2*m+1), Y + a(2*m), X + a(2*j), Y + a(2*j-1))
        assert y[k] == 1 + min(X + a(2*m+2), Y + a(2*m+1), X + a(2*j-1), Y + a(2*j-2))
        inc, diff = V[k] - V[k+1], x[k] - y[k]
        if n >= 2*m + 2:
            six = {-1: (min(2*m+1, a(2*j), a(2*j-1)+1), min(2*m+2, a(2*j-1), a(2*j-2)+1)),
                    0: (min(2*m, a(2*j), a(2*j-1)), min(2*m+1, a(2*j-1), a(2*j-2))),
                    1: (min(2*m, a(2*j)+1, a(2*j-1)), min(2*m+1, a(2*j-1)+1, a(2*j-2)))}[X - Y]
            assert (x[k] - V[k+1] - 1, y[k] - V[k+1] - 1) == six
            if 1 <= j <= m: row = (2*j, 1)
            elif j > m: row = (2*m + 2, 0 if j == m + 1 else -1)
            elif -j < m: row = (-2*j + 2, -1)
            else: assert -j > m; row = (2*m + 2, -1)
            assert not (j == 1 and k == n - 2)
            assert (inc, diff) == (row[0] - (j == 1 or k == n - 2), row[1])
        else:
            assert diff == (1 if k % 2 else -1)
            assert inc == (1 if k == n - 2 else n - k if k % 2 else k + 2)
    if n >= 2*m + 2:
        assert 1 + sum(2*j for j in range(1, m+1)) + sum(2*i+2 for i in range(1, m)) + (n-1-2*m)*(2*m+2) - 2 == value(n, m)
x, y, F = tables(7, 2); V = [min(p, q) for p, q in zip(x[1:], y[1:])]
assert [V[i] - V[i+1] for i in range(5)] == [4, 6, 4, 1, 5] and V[0] == 21 and [(2*k + 3) % 7 - 3 for k in range(1, 7)] == [2, -3, -1, 1, 3, -2]
x, y, F = tables(5, 2); assert [min(x[k], y[k]) for k in (4, 3, 2, 1)] == [1, 2, 6, 10]
print("Section 6: Lemmas 10 and 12, Example 11 and the sums for", count, "pairs (n, m) with n <= 150")

# Section 3.4: Table 2, the game that belongs to w_2, read from the last letter to the first
f = dict(zip("cd", letters(5, 2))); bits, t, S, rows = (0, 1, 0, 0, 0), 0, {1}, []
for x in reversed(word(2)):
    right = (x == "c") == (t % 2 == 0); i = t//2; assert letter(t, right) == x
    bits, t = game_step(5, 2, bits, t, right); S = {y for y in range(5) if f[x][y] in S}
    rows.append((x, "right" if right else "left", (2*i % 5, (2*i + 1) % 5), "".join(map(str, bits)), sorted(S)))
assert rows == [("d", "left", (0, 1), "11000", [3, 4]), ("c", "left", (3, 4), "11000", [2, 3]), ("d", "left", (3, 4), "11000", [1, 2]),
                ("d", "right", (1, 2), "11100", [2, 3, 4]), ("d", "left", (3, 4), "11100", [0, 1, 2]), ("c", "left", (1, 2), "11100", [0, 1, 4]),
                ("d", "left", (1, 2), "11100", [0, 3, 4]), ("c", "left", (4, 0), "11101", [0, 1, 2, 3]), ("d", "left", (4, 0), "11101", [1, 2, 3, 4]),
                ("d", "right", (2, 3), "11111", [0, 1, 2, 3, 4])]

# Section 4: every line of the proof of Proposition 7
def run(w, f, y):
    for x in w: y = f[x][y]
    return y
for m in range(2, 61):
    n = 2*m + 1; f = dict(zip("cd", letters(n, 2))); w = word(m); states = range(n); block = "dd" + "cd"*m
    assert [run("dd", f, y) for y in states] == [1] + list(range(1, 2*m)) + [2*m - 1]
    assert [run("cd", f, y) for y in states] == [2*m, 2*m, 1] + [y - 2 for y in range(3, n)]
    assert all(run("cd"*(y//2), f, y) == 1 for y in range(1, n))
    assert all(run("cd"*m, f, y) == 2*(y//2) + 2 for y in range(1, 2*m))
    assert all(run(block, f, y) == min(2*(y//2) + 2, 2*m) for y in states)                            # equation (3)
    assert [run(block*(m - 1), f, y) for y in states] == [2*m - 2]*2 + [2*m]*(n - 2)
    assert {run(w, f, y) for y in states} == {1} and 2*len(w) == n*n - 5
print("Table 2 and Section 4: every line of the proof for the word w_m, 2 <= m <= 60")

# Figure 2: n = 9, m = 4, ones at 7, 8, 0
R, L = -4*0 % 9, (0 + 4*3) % 9; assert (R, L) == (0, 3) and 2*R % 9 == 0 and 2*L % 9 == 6 and (R - 4) % 9 == 5 and (L + 4) % 9 == 7

# Section 8
six = ([0, 1, 3, 4, 3, 2], [1, 2, 0, 5, 4, 5]); assert eulerian(six, 6) and reset_threshold(six, 6) == 14
for n in range(4, 16):
    for m in range((n - 1)//2 + 1, n):
        if gcd(m, n) == 1:
            r = reset_threshold(letters(n, (-pow(m, -1, n)) % n), n)
            assert r == (2*n - 4 if m == n - 1 else 2*(n - 1 - m)*(m - 1) + 2*n - 5) and r < max(value(n, a) for a in range(1, (n-1)//2 + 1) if gcd(a, n) == 1)
print("Section 8: the example with six states and the observed values for the other g, n <= 15")
print("all checks passed")
