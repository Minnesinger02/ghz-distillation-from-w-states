"""Independent finite-block tests of Proposition 10, including record mixing.

Input columns are indexed by bit masks in little-endian copy order. A record
uses arbitrary local matrices across copies. No routine imports the other tests.
"""
from itertools import product
from math import prod, sqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

RNG = np.random.default_rng(70923)
TOL = 2e-11


def assignments(r, n):
    return np.array([[sum(1 << k for k, site in enumerate(word) if site == i)
                      for i in range(r)] for word in product(range(r), repeat=n)])


def apply(columns, ops):
    out = np.zeros((ops[0].shape[0],) * len(ops), dtype=complex)
    for masks in columns:
        term = ops[0][:, masks[0]]
        for op, mask in zip(ops[1:], masks[1:]):
            term = np.multiply.outer(term, op[:, mask])
        out += term
    return out / sqrt(len(columns))


def record(r, n, d, columns, ops):
    amplitudes = apply(columns, ops)
    diagonal = np.array([amplitudes[(i,) * r] for i in range(d)])
    p = np.vdot(amplitudes, amplitudes).real
    f = abs(diagonal.sum()) ** 2 / d  # Unnormalized squared overlap.
    D = np.array([(1/r)**i.bit_count() * (1-1/r)**(n-i.bit_count())
                  for i in range(2**n)])
    rows = np.array([abs(op)**2 @ D for op in ops])
    s = prod(rows.sum(axis=1))
    b = abs(diagonal)
    assert abs(D.sum()-1) < TOL
    assert np.all(b**2 <= r**n * rows.prod(axis=0) + TOL)
    assert np.sum(b**(2/r))**r <= r**n * s + TOL
    assert np.sum(b**2) <= p + TOL and f <= p + TOL
    assert d**(r-1) * f**(r-1) <= r**n * s * p**(r-2) + TOL
    return p, f, s


def check_event(records, r, n, d):
    p, raw, omega = np.sum(records, axis=0)
    assert 0 < p <= 1+TOL and omega <= 1+TOL
    F = raw / p
    assert -TOL <= F <= 1+TOL
    # Also test the stronger intermediate inequality before omega is dropped.
    assert p * F**(r-1) <= (r**n / d**(r-1)) * omega + TOL
    return p, F


def exact_filter(r, phase):
    # Two assignments with disjoint local labels at every party. Along a
    # path edge k the excitation belongs to k or k+1, forcing equal labels.
    n, d = r-1, 2
    ops = []
    for i in range(r):
        op = np.zeros((2, 2**n), dtype=complex)
        op[0, 1 << i if i < r-1 else 0] = 1
        op[1, 1 << (i-1) if i else 0] = np.exp(1j*phase) if i == 0 else 1
        assert np.allclose(op @ op.conj().T, np.eye(2))
        ops.append(op)
    cols = assignments(r, n)
    event = [record(r, n, d, cols, ops)]
    p, F = check_event(event, r, n, d)
    assert abs(p - 2/r**n) < TOL
    assert abs(F - (1+np.cos(phase))/2) < TOL
    return event[0]


def local_instrument(n, d):
    width = 2**n
    assert 2*d >= width
    a = RNG.normal(size=(2*d, width)) + 1j*RNG.normal(size=(2*d, width))
    q, _ = np.linalg.qr(a)
    ops = q.reshape(2, d, width)
    assert np.allclose(sum(k.conj().T @ k for k in ops), np.eye(width))
    return ops


def main():
    for r in (3, 4, 5):
        events = [exact_filter(r, t) for t in (0, np.pi/2, np.pi)]
        # A shared random choice of three filters, with the choice discarded.
        p, F = check_event(np.asarray(events)/3, r, r-1, 2)
        assert abs(F - .5) < TOL
        print(f"Path filters r={r}, P={p:.10f}, F=1, 1/2, 0; mixed F={F:.6f}")

    count = 0
    for r, n, d in [(3, 1, 2), (3, 2, 4), (3, 3, 6), (4, 2, 3), (5, 2, 3)]:
        assert r**n < d**(r-1)  # The converse really restricts the fidelity.
        cols = assignments(r, n)
        for _ in range(6):
            all_ops = [local_instrument(n, d) for _ in range(r)]
            records = [record(r, n, d, cols, ops) for ops in product(*all_ops)]
            p, _, s = np.sum(records, axis=0)
            assert abs(p-1) < TOL and abs(s-1) < TOL
            check_event(records, r, n, d)
            # Selection depends on the entire tuple of classical records.
            selected = [v for i, v in enumerate(records) if i.bit_count() % 2 == 0]
            p, _ = check_event(selected, r, n, d)
            assert 0 < p < 1
            count += len(records)
    print(f"Checked {count} complex product records and 60 normalized events.")
    print("Product-overlap and conditional-fidelity checks passed.")


if __name__ == "__main__":
    main()
