#!/usr/bin/env python3
"""Exact finite inequalities for A balance bound above 2/7 for finite posets."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product


def require(cond, msg=""):
    """Enforce a check unconditionally, including under Python -O/-OO."""
    if not cond:
        raise ValueError(f"Verification check failed: {msg}")


def exp_upper(x, degree=20):
    """Bound the exponential series by replacing its tail with a geometric sum."""
    x = Q(x)
    require(0 <= x < degree + 2, ("exp_upper range", x, degree))
    term = total = Q(1)
    for j in range(1, degree + 1):
        term *= x / j
        total += term
    return total + (term * x / (degree + 1)) / (1 - x / (degree + 2))


def check_diagrams():
    diagrams = [tuple(reversed(rows))
                for rows in combinations_with_replacement(range(5), 4)]
    require(len(diagrams) == 70, ("diagram count", len(diagrams)))
    height = {d: sum(row > 0 for row in d) for d in diagrams}
    for outer in diagrams:
        members = [d for d in diagrams if all(x <= y for x, y in zip(d, outer))]
        loss = Q(31, 2) - sum(Q(11, 2) - height[d] - d[0]
                              for d in members if d[0] > 0)
        tall = sum(height[d] >= 3 for d in members)
        short = len(members) - tall
        require(loss >= 0 and (height[outer] >= 3 or loss >= 1), outer)
        require(tall >= 5 * (1 - loss) and short >= 9 * (1 - loss), outer)
        if outer == (3, 2, 1, 0):
            require((loss, tall, short) == (0, 5, 9), ("staircase", loss, tall, short))
    return len(diagrams)


def check_crossing(a, offset, mu, lam, center, cutoff):
    """Scalar comparisons in the last part of the crossing theorem."""
    require(3 + offset + mu * center + 4 * center < 4, "crossing span < 4")
    budget = offset + 21 * center - Q(3, 2)
    require(budget > 0 and 0 <= mu < 15, ("budget/mu", budget, mu))
    u_low = center - budget / (17 - mu)
    require(u_low > budget, ("u_low > budget", u_low, budget))
    ratio_high = u_low / (u_low - budget)
    require(ratio_high < 4, ("ratio_high < 4", ratio_high))
    w_high = budget / (5 - ratio_high)
    beta_low = u_low - w_high
    require(beta_low > 0, ("beta_low > 0", beta_low))
    witness_mass = 1 - (budget + cutoff - center) / beta_low
    require(witness_mass >= 2 * lam / (2 * lam + 1) > 0, ("witness_mass", witness_mass))
    margin = 5 * (2 * center - cutoff - budget) - a
    require(margin > 0, ("margin > 0", margin))
    return margin


def certify(a):
    require(Q(2, 7) < a < Q(1, 3), ("a range", a))
    lam = a / (1 - 2 * a)
    T = a * lam
    K = 3 * a - 1 + T
    U = (4 * a - 1) / 2
    star = U / a
    k = K - T * star
    u0 = K / lam
    require(k == 7 * a / 2 - 1 and u0 - U == k / lam, ("k/u0", k, u0))
    require(0 < k < K < a and 0 < star < 1 and 0 < U < u0 < Q(1, 9), "scalar ordering")
    forward_budget = K + 21 * U - Q(3, 2)
    require(forward_budget > 0 and 3 + K + 2 * U < 4, "forward budget")
    dmax = 4 * forward_budget / 21

    def rebate(s):
        return T * min(s, star)

    def neg(s):
        return a * s**2 / (1 - s)

    def cap(s):
        return max(2 + 2 * K - rebate(s), 2 + K + dmax)

    require(rebate(1) == K - k, "rebate(1)")
    require(T * star == T * (1 + 2 * star) / 3 - neg(Q(1, 3)), "rebate meeting")
    for s, t in product((Q(0), Q(1, 3)), (Q(0), star, Q(1))):
        require(T * (s + t - s * t) - neg(s) >= rebate(t), ("rebate endpoint", s, t))
    require(3 - 3 * a > cap(0), "fork")

    limit = Q(9, 10)
    e_bound = Q(11, 4)
    require(1 - e_bound * a > 0 and e_bound / (1 - limit) >= 4, "exp limit")
    require((1 - e_bound * a) / (1 - limit) - 2 + 4 * a >= 1, "limit tail")
    require(2 - 4 * a + 1 >= 1, "limit span")
    require(3 - 4 * a + 1 > cap(limit), "limit cap")
    basic, large, split = Q(3, 50), Q(19, 50), Q(3, 5)
    require(basic <= large <= 1 and 4 - 8 * a + basic + large > cap(0), "large pair")
    print('  Scalars, D-window rebate, fork and large-s cutoff: PASS')

    for name, offset, mu in [('I', k, lam), ('II', dmax, Q(0))]:
        margin = check_crossing(a, offset, mu, lam, U, u0)
        print(f'  Crossing {name}: PASS (5 F_min - a = {margin})')

    @cache
    def lower_f(lo, hi):
        base = 2 - lo
        positive = sum(max(Q(0), 1 - a * base**m,
                           Q(1, 2) - a * base**(m - 2) * (Q(3, 2) - lo))
                       for m in range(2, 22))
        return positive - neg(hi)

    intervals = [(Q(i, 1000), Q(i + 1, 1000)) for i in range(900)]
    require(intervals[0][0] == 0 and intervals[-1][1] == limit, "interval endpoints")
    for lo, hi in intervals:
        lower = lower_f(lo, hi)
        require(lower >= basic, (lo, hi))
        if hi >= split:
            require(lower >= large, (lo, hi))
        if hi >= Q(1, 3):
            require(2 - 4 * a + lower >= 1, (lo, hi))
        mixed = 3 - 4 * a + lower + a * max(1 - hi, 2 - 3 * hi)
        require(mixed > cap(lo), (lo, hi))
    print(f'  Pair tails, rebate and mixed windows: {len(intervals)} intervals on [0,9/10): PASS')

    def concave_lower(lo, hi):
        return min(lo * (1 - lo), hi * (1 - hi))

    step = Q(3, 80)
    sides = [(i * step, (i + 1) * step) for i in range(16)]
    require(sides[0][0] == 0 and sides[-1][1] == split, "side endpoints")
    cells = 0
    for (lo, hi), (v, w) in product(sides, repeat=2):
        r_low, r_high = a * (lo + v), a * (hi + w)
        conc = a * (concave_lower(lo, hi) + concave_lower(v, w))
        linear = max(6 - 41 * a / 3 + 5 * r_low / 6,
                     6 - 38 * a / 3 - 2 * r_high / 3,
                     6 - 40 * a / 3 + 2 * a * max(lo, v) / 3,
                     6 - 12 * a - 6 * a * min(hi, w),
                     6 - 14 * a + (6 * r_low + conc) / 5)
        pair = 4 - 8 * a + lower_f(lo, hi) + lower_f(v, w)
        require(max(pair, linear - neg(hi) - neg(w)) > cap(lo), (lo, hi, v, w))
        cells += 1
    require(cells == 256, ("cells", cells))
    print(f'  Case C: {len(sides)} x {len(sides)} = {cells} cells, pair and five linear bounds: PASS')


def main():
    print(f'Young diagrams: {check_diagrams()} shapes in the 4 x 4 square: PASS')
    require(exp_upper(Q(1)) < Q(11, 4) and exp_upper(Q(2)) < 9, "exp bounds")
    print('Exponential series: exp(1) < 11/4 and exp(2) < 9: PASS')
    for a in (Q(1429, 5000), Q(28581, 100000)):
        print(f'a = {a}')
        certify(a)
    print('PASS')


if __name__ == '__main__':
    main()
