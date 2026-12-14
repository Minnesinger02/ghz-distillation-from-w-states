"""Independent high precision regression cases for GHZ distillation from W states.
Run with Python 3 and mpmath. This file does not import or alter external tests.
Values of U are in bits unless nats are explicitly requested.
"""
import mpmath as mp

mp.mp.dps = 48
F = mp.mpf
LOG2 = mp.log(2)


def fp_nats(d):
    # Avoid 1-sqrt(1-4d) near zero. Use the repeated-root limit at 1/4.
    if d == F("0.25"):
        return F(2)
    if not 0 < d < F("0.25"):
        raise ValueError("determinant outside the derivative domain")
    v = mp.sqrt(1 - 4*d)
    return mp.log((1+v)**2/(4*d))/v


def w(d):
    return d*fp_nats(d) if d else F(0)


def entropy_nats(d):
    if not d:
        return F(0)
    p = 2*d/(1+mp.sqrt(1-4*d))
    return -p*mp.log(p)-(1-p)*mp.log1p(-p)


def split(f, nodes):
    p = sorted(set(nodes))
    return mp.fsum(mp.quad(f, [a, b]) for a, b in zip(p, p[1:]) if b > a)


def J_nats(a):
    def part(i):
        def term(t):
            b = sum(min(t, x) for j, x in enumerate(a) if j != i)
            return b * fp_nats(t*b) if b*t else F(0)
        return split(term, [0, a[i]] + [u for u in a if 0 < u < a[i]])
    return mp.fsum(part(i) for i in range(len(a)))


def U_direct(A, s, b):
    return (J_nats([A] + [s*q for q in b]) - entropy_nats(A*s*sum(b))) / LOG2


def U_integral(A, s, b):
    def integrand(v):
        m = sum(t > v for t in b)
        if not m or v == 0:
            return F(0)
        z = sum(min(t, v) for t in b)/v - 1
        X = s*v
        P = min(X, A)
        return m*(w(X*(P+z*X))-w((1+z)*X*P)/(1+z))/v
    return split(integrand, [0, *b, min(max(b), A/s)]) / LOG2


def check_integrals():
    cases = [("0.2", "1", ["0.2", "0.2"]),
             ("0.05", "1.3", ["0.25", "0.15"]),
             ("0.3", "0.5", ["0.3", "0.1"]),
             ("0.1", "2", ["0.1", "0.15"]),
             ("0.02", "0.7", ["0.4", "0.2"])]
    for a, s, b in cases:
        params = F(a), F(s), list(map(F, b))
        direct = U_direct(*params)
        via = U_integral(*params)
        print("U in bits", mp.nstr(direct, 18),
              "absolute difference", mp.nstr(abs(direct-via), 3))
        assert abs(direct-via) < F("1e-40")

    # Above all other weights, min(A,X)=X pointwise in the integral.
    cases = [("0.18077906034419453", "0.4954334316766753",
              ["0.06851392561204571", "0.31237248550316954"]),
             ("0.19976648508831835", "0.4296138218670336",
              ["0.032753841943756405", "0.33246889102485516"]),
             ("0.12640066012736653", "0.6215276257987588",
              ["0.19850078589523895", "0.19742627739048763"])]
    for a, s, b in cases:
        A, s, b = F(a), F(s), list(map(F, b))
        assert A > s*max(b) and A + F("0.02") + s*sum(b) <= 1
        increase = U_direct(A+F("0.02"), s, b) - U_direct(A, s, b)
        print("constant region, clearance", mp.nstr(A-s*max(b), 9),
              "computed increase", mp.nstr(increase, 4))
        assert abs(increase) < F("1e-40")

    for x, y in [(F(1)/4, F(1)/4), (F(3)/4, F(1)/12), (F("0.5"), F("0.5"))]:
        val = J_nats([x, y, F(0), F(0)])
        assert abs(val - entropy_nats(x*y)) < F("1e-40")
    print("two active weights including D=1/4: passed")


def check_complex_branches():
    # Initial vacuum and all three single excitations have amplitude 1/2.
    # Two fixed K_sign with u=1/2 act at A and B, with no intermediate correction.
    for a in [-1, 1]:
        for b in [-1, 1]:
            vac = (1 + mp.j*(a+b)/mp.sqrt(2))/4
            t = [1/(4*mp.sqrt(2)), 1/(4*mp.sqrt(2)), F(1)/4]
            prob = abs(vac)**2 + sum(x*x for x in t)
            assert abs(prob - F(4+a*b)/16) < F("1e-42")
            # Removing a vacuum phase without changing the next local basis
            # predicts 1/4 for every branch, incompatible with these values.
            assert abs(prob-F(1)/4) > F("0.06")
    print("two uncorrected complex flags: probabilities 5/16, 3/16, 3/16, 5/16")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    print("mpmath", mp.__version__, "decimal digits", mp.mp.dps)
    check_integrals()
    check_complex_branches()
    print("High precision regression checks passed.")
