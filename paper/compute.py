"""Exact equilibrium of the extremal systems of Step 17, in rational arithmetic."""
from __future__ import annotations

from fractions import Fraction
from math import factorial

from ouropen_emit import Emitter


def convolve(a: list[Fraction], b: list[Fraction], top: int) -> list[Fraction]:
    """Product of two generating polynomials, cut off above degree top."""
    out = [Fraction(0)] * (top + 1)
    for i, u in enumerate(a):
        if u and i <= top:
            for j, w in enumerate(b):
                if i + j > top:
                    break
                out[i + j] += u * w
    return out


def power(law: list[Fraction], copies: int, top: int) -> list[Fraction]:
    out = [Fraction(1)]
    for _ in range(copies):
        out = convolve(out, law, top)
    return out + [Fraction(0)] * (top + 1 - len(out))


def allocations(x, types, hubs):
    """Mass-action and exact mean numbers of hubs for given occupancy laws.

    types is a list of pairs (copies, law). The first entry of both results is
    the free state. The common factor exp(-x) of the Poisson weights cancels.
    """
    predicted = [x] + [
        n * sum(s * q for s, q in enumerate(law)) for n, law in types
    ]
    assert sum(predicted) == hubs, 'the mass balance fails'
    places = [[x**l / Fraction(factorial(l)) for l in range(hubs + 1)]]
    places += [power(law, n, hubs) for n, law in types]
    exact = []
    total = None
    for i, own in enumerate(places):
        rest = [Fraction(1)] + [Fraction(0)] * hubs
        for j, other in enumerate(places):
            if j != i:
                rest = convolve(rest, other, hubs)
        z = sum(own[c] * rest[hubs - c] for c in range(hubs + 1))
        assert total is None or total == z
        total = z
        exact.append(sum(c * own[c] * rest[hubs - c]
                         for c in range(hubs + 1)) / z)
    assert sum(exact) == hubs
    return predicted, exact


def spike(d: int, p: Fraction, eps: Fraction) -> list[Fraction]:
    """Full with probability p, each intermediate value with probability eps."""
    law = [1 - p - (d - 1) * eps] + [eps] * (d - 1) + [p]
    assert all(q > 0 for q in law) and sum(law) == 1
    return law


def step17(n: int, p: Fraction, eps: Fraction):
    """The system of Step 17 with M = n^2 and free count eps."""
    hubs = n * n
    first = spike(n, p, eps)
    mean_first = sum(s * q for s, q in enumerate(first))
    between = Fraction(n * (n + 1), 2)
    q = ((hubs - eps - n * mean_first) / n - eps * between) / (n + 1)
    return allocations(eps, [(n, first), (n, spike(n + 1, q, eps))], hubs)


def misplaced(predicted, exact) -> Fraction:
    return sum(abs(a - b) for a, b in zip(predicted, exact)) / 2


def rows_tex(rows: list[list[str]]) -> str:
    """Table rows in LaTeX."""
    return '\n'.join(' & '.join(row) + r' \\' for row in rows)


def main() -> None:
    em = Emitter()
    p = Fraction(1, 10)
    rows = []
    for n in (1, 2, 3, 4):
        fracs = [
            misplaced(*step17(n, p, Fraction(1, 10**k))) / n**2
            for k in (2, 4, 6, 8, 10)
        ]
        em.check(f'below_limit_n{n}', all(f < 1 for f in fracs))
        em.check(f'near_limit_n{n}', abs(fracs[-1] - (1 - p)) < Fraction(1, 100))
        rows.append([str(n), str(n * n)] + [f'{float(f):.4f}' for f in fracs])
        if n == 4:
            # Sign of the change on the first type, row n = 4 of the table.
            more = []
            for k in (2, 4, 6, 8, 10):
                predicted, exact = step17(n, p, Fraction(1, 10**k))
                more.append(exact[1] > predicted[1])
            em.check('row4_sign', more == [False, False, True, True, True])
            em.check('row4_not_monotone', fracs[0] > fracs[1] < fracs[2])
            em.emit('frac_n4_e2', f'{float(fracs[0]):.4f}')
    em.emit_table('family', rows_tex(rows))
    predicted, exact = step17(2, p, Fraction(1, 10**6))
    em.emit('ex_pred_a', f'{float(predicted[1]):.4f}')
    em.emit('ex_pred_b', f'{float(predicted[2]):.4f}')
    em.emit('ex_exact_a', f'{float(exact[1]):.4f}')
    em.emit('ex_exact_b', f'{float(exact[2]):.4f}')
    em.emit('ex_D', f'{float(misplaced(predicted, exact)):.4f}')
    # Step 18 with M = 1: x = 1/2 and one half-full site.
    half = Fraction(1, 2)
    pred, ex = allocations(half, [(1, [half, half])], 1)
    em.check('one_sixth', misplaced(pred, ex) == Fraction(1, 6))
    em.check('constant', 36 * 2**26 + 264 + 112 * 108 + 6000 * 1024 < 2**33)
    em.save()


if __name__ == '__main__':
    main()
