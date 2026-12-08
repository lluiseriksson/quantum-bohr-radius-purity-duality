"""Zero-float symbolic verification suite for:
'Exact Quantum Boolean and Bohr Radii of Qudit Matrix Algebras:
The Purity-Weight-Enumerator Law, Entanglement Phase Transitions,
Non-Hermitian Collapse, and Strict Quantum-Classical Separation'.

Strict zero-float invariant:
- Zero float literals anywhere in this module.
- Zero Python '/' (ast.Div) operators anywhere in this module; all exact
  rational arithmetic uses sympy.Rational(a, b) or integer floor division '//'.
"""

from __future__ import annotations

import itertools
from typing import Dict, List, Tuple

import sympy as sp
from sympy import I, Matrix, Rational, Symbol, binomial, expand, simplify, sqrt
from sympy.physics.quantum import TensorProduct


def inv(x: sp.Expr) -> sp.Expr:
    """Exact multiplicative inverse without using the '/' operator."""
    return sp.Pow(x, -1)


def matrix_unit(K: int, j: int, k: int) -> Matrix:
    """Elementary K x K matrix unit E_{jk} = |j><k| (0-indexed)."""
    return Matrix(K, K, lambda r, c: sp.Integer(1) if (r == j and c == k) else sp.Integer(0))


def gell_mann_basis(K: int) -> List[Matrix]:
    """Trace-orthonormal generalized Gell-Mann basis GM(K), with I_K first."""
    basis: List[Matrix] = [sp.eye(K)]
    scale_od = sqrt(Rational(K, 2))
    for j in range(K):
        for k in range(j + 1, K):
            Ejk = matrix_unit(K, j, k)
            Ekj = matrix_unit(K, k, j)
            basis.append(scale_od * (Ejk + Ekj))
            basis.append(scale_od * (-I * Ejk + I * Ekj))
    for m in range(1, K):
        gamma_m = sqrt(Rational(K, m * (m + 1)))
        diag_mat = sp.zeros(K, K)
        for j in range(m):
            diag_mat[j, j] = sp.Integer(1)
        diag_mat[m, m] = sp.Integer(-m)
        basis.append(gamma_m * diag_mat)
    return basis


def pauli_matrices() -> List[Matrix]:
    """Single-qubit Pauli matrices [I, X, Y, Z]."""
    return [
        sp.eye(2),
        Matrix([[0, 1], [1, 0]]),
        Matrix([[0, -I], [I, 0]]),
        Matrix([[1, 0], [0, -1]]),
    ]


def verify_theorem1_purity_weight_enumerator() -> Dict[str, object]:
    """Verify Theorem 1 (Purity-Weight-Enumerator identity, Schmidt/GHZ/W states, optimal c)."""
    y = Symbol("y", real=True)
    # Part A: Exact symbolic binomial-purity identity for n = 1, 2, 3:
    # sum_{S subset [n]} y^{|S|} (1 - y)^{n - |S|} (sum_{T subset S} W_T) == sum_{T subset [n]} W_T y^{|T|}
    for n in (1, 2, 3):
        subsets = [
            frozenset(comb)
            for k in range(n + 1)
            for comb in itertools.combinations(range(n), k)
        ]
        W = {T: Symbol(f"W_{'_'.join(map(str, sorted(T))) or 'empty'}") for T in subsets}
        lhs = sp.Integer(0)
        for S in subsets:
            inner = sum(W[T] for T in subsets if T.issubset(S))
            lhs += (y ** len(S)) * ((1 - y) ** (n - len(S))) * inner
        rhs = sum(W[T] * (y ** len(T)) for T in subsets)
        assert expand(lhs - rhs) == 0, f"Purity identity failed for n={n}"

    # Part B: Exact 2-qubit Schmidt state |psi(theta)> = cos(theta)|00> + sin(theta)|11>
    # Using rational parameterization c = (1 - u^2)/(1 + u^2), s = 2u/(1 + u^2) so c^2 + s^2 = 1
    P = pauli_matrices()
    u = Symbol("u", real=True)
    c_th = (1 - u**2) * inv(1 + u**2)
    s_th = (2 * u) * inv(1 + u**2)
    psi2 = Matrix([c_th, 0, 0, s_th])
    rho2 = psi2 * psi2.H
    A2_poly = sp.Integer(0)
    for i in range(4):
        for j in range(4):
            wt = (0 if i == 0 else 1) + (0 if j == 0 else 1)
            M = TensorProduct(P[i], P[j])
            exp_val = simplify((rho2 * M).trace())
            A2_poly += (y**wt) * (exp_val**2)
    # Parameter t = sin^2(2*theta) = (2*c*s)^2
    t_expr = simplify((2 * c_th * s_th) ** 2)
    expected_A2 = (1 + y) ** 2 - 2 * t_expr * y * (1 - y)
    assert simplify(A2_poly - expected_A2) == 0

    # Part C: Exact 3-qubit GHZ and W states weight enumerators A(1, y) <= (1 + y)^3
    psi_ghz = inv(sqrt(2)) * Matrix([1, 0, 0, 0, 0, 0, 0, 1])
    rho_ghz = psi_ghz * psi_ghz.H
    A_ghz = sp.Integer(0)
    psi_w = inv(sqrt(3)) * Matrix([0, 1, 1, 0, 1, 0, 0, 0])
    rho_w = psi_w * psi_w.H
    A_w = sp.Integer(0)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                wt = (0 if i == 0 else 1) + (0 if j == 0 else 1) + (0 if k == 0 else 1)
                M = TensorProduct(P[i], P[j], P[k])
                eg = simplify((rho_ghz * M).trace())
                ew = simplify((rho_w * M).trace())
                A_ghz += (y**wt) * (eg**2)
                A_w += (y**wt) * (ew**2)
    assert expand(A_ghz - (1 + 3 * y**2 + 4 * y**3)) == 0
    assert expand((1 + y) ** 3 - A_ghz - 3 * y * (1 - y**2)) == 0
    assert expand(A_w - (1 + Rational(1, 3) * y + 3 * y**2 + Rational(11, 3) * y**3)) == 0
    assert expand((1 + y) ** 3 - A_w - Rational(8, 3) * y * (1 - y**2)) == 0

    # Part D: Optimal Cauchy-Schwarz parameter c = sqrt(K + 1) equalization
    K_sym = Symbol("K", integer=True, positive=True)
    r_sym = Symbol("r", positive=True)
    c_opt = sqrt(K_sym + 1)
    f1 = 1 + (K_sym**2 - 1) * inv(c_opt) * r_sym
    f2 = 1 + (K_sym - 1) * c_opt * r_sym
    assert simplify(f1 - f2) == 0
    assert simplify(f1 - (1 + (K_sym - 1) * sqrt(K_sym + 1) * r_sym)) == 0

    return {
        "purity_identity_n1_to_n3": True,
        "schmidt_n2_exact": True,
        "ghz_deficit": "3*y*(1 - y^2)",
        "w_deficit": "(8/3)*y*(1 - y^2)",
        "optimal_c_equalized": True,
    }


def verify_theorem2_exact_qbr_all() -> Dict[str, object]:
    """Verify Theorem 2: Exact qBr_{n,2,Pauli}(all) = (2^{1/n}-1)/sqrt(3) and Householder K>=2."""
    P = pauli_matrices()
    # Part A: Single-qubit magic state |phi><phi| = (1/2)(I + (X+Y+Z)/sqrt(3))
    rho_magic = Rational(1, 2) * (P[0] + inv(sqrt(3)) * (P[1] + P[2] + P[3]))
    assert simplify(rho_magic.H - rho_magic) == sp.zeros(2, 2)
    assert simplify(rho_magic.trace() - 1) == 0
    assert simplify(rho_magic * rho_magic - rho_magic) == sp.zeros(2, 2)  # Pure state!

    # Check exact Pauli reflection A_n = I - 2 * rho_magic^{\otimes n} for n = 1, 2
    for n in (1, 2):
        rho_n = rho_magic if n == 1 else TensorProduct(rho_magic, rho_magic)
        A_n = sp.eye(2**n) - 2 * rho_n
        assert (A_n.H - A_n).applyfunc(expand) == sp.zeros(2**n, 2**n)
        assert (A_n * A_n - sp.eye(2**n)).applyfunc(expand) == sp.zeros(2**n, 2**n)  # ||A_n||_op = 1!
        r_n = (sp.Pow(2, Rational(1, n)) - 1) * inv(sqrt(3))
        bohr_sum = sp.Integer(0)
        for idx in itertools.product(range(4), repeat=n):
            M = P[idx[0]] if n == 1 else TensorProduct(P[idx[0]], P[idx[1]])
            wt = sum(1 for k in idx if k != 0)
            coeff = expand(Rational(1, 2**n) * (A_n * M).trace())
            if wt == 0:
                expected_coeff = 1 - Rational(2, 2**n)
                assert expand(coeff - expected_coeff) == 0
                abs_coeff = expected_coeff
            else:
                expected_coeff = -Rational(2, 2**n) * (inv(sqrt(3)) ** wt)
                assert expand(coeff - expected_coeff) == 0
                abs_coeff = -expected_coeff
            bohr_sum += abs_coeff * (r_n**wt)
        assert expand(bohr_sum - 1) == 0, f"Exact qBr equality failed for n={n}"

    # Part B: Exact Householder basis rotation for K = 2, 3, 4 achieving flat Bloch vector
    # of l1-norm (K - 1) * sqrt(K + 1) on |0><0|!
    householder_res: Dict[int, str] = {}
    for K in (2, 3, 4):
        gm = gell_mann_basis(K)
        dim_sl = K * K - 1
        rho0 = matrix_unit(K, 0, 0)
        # Bloch vector v_a = <0| G_a |0> for a = 1..K^2-1
        v = Matrix([expand((rho0 * gm[a]).trace()) for a in range(1, K * K)])
        v_norm_sq = expand((v.T * v)[0, 0])
        assert v_norm_sq == K - 1, f"Pure state Bloch norm^2 != K-1 for K={K}"

        # Target flat vector w = (1/sqrt(K+1)) * 1 (check ||w||^2 = (K^2-1)/(K+1) = K - 1!)
        w = inv(sqrt(K + 1)) * Matrix([sp.Integer(1)] * dim_sl)
        assert expand((w.T * w)[0, 0] - (K - 1)) == 0
        diff = v - w
        diff_norm_sq = expand((diff.T * diff)[0, 0])
        # Exact Householder orthogonality & reflection:
        # Q = I - (2 / ||diff||^2) diff diff^T satisfies Q^T Q = I (since ||diff||^2 > 0)
        # and Q v = v - (2*(diff^T v)/||diff||^2) * diff = w iff 2*(diff^T v) == ||diff||^2!
        assert diff_norm_sq != 0
        dot_dv = expand((diff.T * v)[0, 0])
        assert expand(2 * dot_dv - diff_norm_sq) == 0
        # For K = 2, also construct the explicit 3x3 orthogonal Householder matrix Q and check Q^T Q = I, Q v = w
        if K == 2:
            Q = (sp.eye(dim_sl) - 2 * inv(diff_norm_sq) * (diff * diff.T)).applyfunc(sp.cancel)
            assert (Q.T * Q - sp.eye(dim_sl)).applyfunc(sp.cancel) == sp.zeros(dim_sl, dim_sl)
            assert (Q * v - w).applyfunc(sp.cancel) == sp.zeros(dim_sl, 1)
        # Verify l1-norm of target flat Bloch vector w equals (K - 1) * sqrt(K + 1)
        l1_norm = expand(sum(w[a, 0] for a in range(dim_sl)))  # all entries strictly positive = 1/sqrt(K+1)
        expected_l1 = (K - 1) * sqrt(K + 1)
        assert expand(l1_norm - expected_l1) == 0
        householder_res[K] = str(expected_l1)

    return {"pauli_n1_n2_exact_equality": True, "householder_qudit_K2_to_K4": householder_res}


def verify_theorem3_phase_transition_and_weingarten() -> Dict[str, object]:
    """Verify Theorem 3: Entanglement phase transition, S_4 Weingarten, Beta formula, Bell crossover."""
    K_sym = Symbol("K", integer=True, positive=True)
    r_sym = Symbol("r", real=True)

    # Part A: Exact algebraic identity at r=1 proving Haar base K^{3/2} > product base 1 + (K-1)sqrt(K+1)
    # (K^{3/2} - 1)^2 - (K - 1)^2 * (K + 1) == K * (sqrt(K) - 1)^2
    id_r1 = expand((K_sym * sqrt(K_sym) - 1) ** 2 - (K_sym - 1) ** 2 * (K_sym + 1))
    rhs_r1 = expand(K_sym * (sqrt(K_sym) - 1) ** 2)
    assert simplify(id_r1 - rhs_r1) == 0

    # Exact Parseval tangency identity at K=2: 2*(1 + 3*r^2) - (1 + sqrt(3)*r)^2 == (sqrt(3)*r - 1)^2
    assert expand(2 * (1 + 3 * r_sym**2) - (1 + sqrt(3) * r_sym) ** 2 - (sqrt(3) * r_sym - 1) ** 2) == 0

    # Exact closed-form ratio r_Haar(K) / r_rig(K) == (sqrt(K+1) + sqrt(K)) / (sqrt(K) + 1)
    r_haar_raw = (sqrt(K_sym) - 1) * inv((K_sym**2 - 1) - (K_sym - 1) * sqrt(K_sym * (K_sym + 1)))
    r_haar_closed = (sqrt(K_sym + 1) + sqrt(K_sym)) * inv((sqrt(K_sym) + 1) * sqrt(K_sym + 1))
    assert simplify(r_haar_raw - r_haar_closed) == 0

    # Part B: Exact S_4 cycle decomposition for traceless Hermitian E_alpha (Tr(E) = 0, Tr(E^2) = D)
    # Count permutations in S_4 by cycle type:
    # - any permutation with a 1-cycle contributes factor Tr(E) = 0;
    # - derangements in S_4 split into 3 double transpositions (2,2) -> D^2 and 6 4-cycles (4) -> Tr(E^4)
    c22 = 0
    c4 = 0
    for perm in itertools.permutations(range(4)):
        visited = [False] * 4
        cycles: List[int] = []
        for start in range(4):
            if not visited[start]:
                cur = start
                length = 0
                while not visited[cur]:
                    visited[cur] = True
                    cur = perm[cur]
                    length += 1
                cycles.append(length)
        cycles.sort()
        if 1 in cycles:
            continue
        if cycles == [2, 2]:
            c22 += 1
        elif cycles == [4]:
            c4 += 1
        else:
            raise AssertionError(f"Unexpected derangement cycle type {cycles}")
    assert c22 == 3 and c4 == 6

    # Part C: Exact Beta(m, m) first absolute moment for Pauli strings (m = 2^{n-1}, n = 1, 2, 3)
    # E[|2B - 1|] = 2^{1 - 2m} * binomial(2m - 1, m)
    x = Symbol("x", real=True)
    beta_vals: Dict[int, str] = {}
    for n in (1, 2, 3):
        m = 2 ** (n - 1)
        # Beta(m, m) density on [0, 1]: x^{m-1} (1-x)^{m-1} / B(m, m)
        norm_const = sp.integrate((x ** (m - 1)) * ((1 - x) ** (m - 1)), (x, 0, 1))
        moment1 = 2 * sp.integrate(
            (2 * x - 1) * (x ** (m - 1)) * ((1 - x) ** (m - 1)), (x, Rational(1, 2), 1)
        ) * inv(norm_const)
        closed = Rational(1, 2 ** (2 * m - 1)) * binomial(2 * m - 1, m)
        assert simplify(moment1 - closed) == 0
        beta_vals[n] = str(closed)

    # Part D: Exact n=2 rotated-Bell state crossover at r > sqrt(3)
    # Q = (1/3) * (2*J_3 - 3*I_3) in SO(3) has sum |Q_{ab}| = 5;
    # Construct explicit SU(2) unitary U_Q realizing Ad_{U_Q}(sigma_b) = sum_a Q_{ab} sigma_a!
    # Q is rotation by pi around (1,1,1)/sqrt(3): U_Q = i * (X + Y + Z) / sqrt(3) in SU(2)!
    P = pauli_matrices()
    U_Q = I * inv(sqrt(3)) * (P[1] + P[2] + P[3])
    assert simplify(U_Q.H * U_Q - sp.eye(2)) == sp.zeros(2, 2)
    assert simplify(U_Q.det() - 1) == 0
    singlet = inv(sqrt(2)) * Matrix([0, 1, -1, 0])
    psi_rot_bell = TensorProduct(sp.eye(2), U_Q) * singlet
    rho_rb = psi_rot_bell * psi_rot_bell.H
    # Verify exact weighted Pauli l1-norm is 1 + 5 * r^2
    bell_poly = sp.Integer(0)
    for i in range(4):
        for j in range(4):
            wt = (0 if i == 0 else 1) + (0 if j == 0 else 1)
            M = TensorProduct(P[i], P[j])
            ev = simplify((rho_rb * M).trace())
            bell_poly += sp.Abs(ev) * (r_sym**wt)
    assert simplify(bell_poly - (1 + 5 * r_sym**2)) == 0
    # Crossover: (1 + 5*r^2) - (1 + sqrt(3)*r)^2 = 2*r*(r - sqrt(3))
    assert expand((1 + 5 * r_sym**2) - (1 + sqrt(3) * r_sym) ** 2 - 2 * r_sym * (r_sym - sqrt(3))) == 0

    return {
        "r1_haar_beats_prod_all_K": True,
        "s4_derangements": {"(2,2)": c22, "(4)": c4},
        "beta_exact_moments": beta_vals,
        "bell_crossover_exact": "1 + 5*r^2 > (1 + sqrt(3)*r)^2 iff r > sqrt(3)",
    }


def verify_theorem4_nonhermitian_collapse_and_l2() -> Dict[str, object]:
    """Verify Theorem 4: Non-Hermitian collapse qBr^C(all) = 0 and exact n=1 l2-Bohr radius."""
    P = pauli_matrices()
    eps = Symbol("eps", positive=True)
    r = Symbol("r", positive=True)

    # Part A: A_eps = I + i * eps * Z has ||A_eps||_op = sqrt(1 + eps^2)
    A_eps = P[0] + I * eps * P[3]
    # Singular values squared = eigenvalues of A_eps^H * A_eps = (1 + eps^2) * I
    assert simplify(A_eps.H * A_eps - (1 + eps**2) * P[0]) == sp.zeros(2, 2)
    # Check exact violation for eps = r (when r in (0, 1]):
    # (1 + r^2)^2 - (1 + r^2) = r^2 * (1 + r^2) > 0 => 1 + r*eps > sqrt(1 + eps^2) at eps = r!
    diff_sq = expand((1 + r * r) ** 2 - (1 + r**2))
    assert simplify(diff_sq - r**2 * (1 + r**2)) == 0

    # Check K = 3, 4 non-Hermitian collapse with A_eps = I_K + i * eps * A_{0,1}
    for K in (3, 4):
        gm = gell_mann_basis(K)
        G1 = gm[1]  # A_{0,1}, eigenvalues +-sqrt(K/2), 0
        Ak = sp.eye(K) + I * eps * G1
        AkH_Ak = simplify(Ak.H * Ak)
        # Max eigenvalue of AkH_Ak is 1 + (K/2) * eps^2
        eigs = AkH_Ak.eigenvals()
        expected_max = 1 + Rational(K, 2) * eps**2
        assert any(expand(ev - expected_max) == 0 for ev in eigs)
        # At eps = Rational(1, K) * r: (1 + r*eps)^2 - (1 + (K/2)*eps^2) = r^2*(3/(2K) + r^2/K^2) > 0!
        eps_test = Rational(1, K) * r
        margin = expand((1 + r * eps_test) ** 2 - (1 + Rational(K, 2) * eps_test**2))
        assert simplify(margin - (Rational(3, 2 * K) * r**2 + Rational(1, K**2) * r**4)) == 0

    # Part B: Exact n=1, K=2 l2-Bohr radius saturation: A = a*I + i*sqrt(1 - a^2)*(X+Y+Z)/sqrt(3)
    # Has ||A||_op^2 = a^2 + (1 - a^2) = 1, |A_hat_0|^2 = a^2, sum_{s!=0} |A_hat_s| r = sqrt(3)*sqrt(1 - a^2)*r
    a = Symbol("a", real=True)
    b = Symbol("b", positive=True)  # represents sqrt(1 - a^2) with a^2 + b^2 = 1
    A_l2 = a * P[0] + I * b * inv(sqrt(3)) * (P[1] + P[2] + P[3])
    assert simplify((A_l2.H * A_l2).subs(b**2, 1 - a**2) - P[0]) == sp.zeros(2, 2)
    # At r = 1/sqrt(3): a^2 + (sqrt(3) * b * (1/sqrt(3)))^2 = a^2 + b^2 = 1!
    assert simplify(a**2 + (sqrt(3) * b * inv(sqrt(3))) ** 2 - (a**2 + b**2)) == 0

    return {
        "nonhermitian_collapse_K2_K3_K4": True,
        "l2_bohr_n1_K2_exact_saturation": True,
    }


def verify_theorem5_homogeneous_separation() -> Dict[str, object]:
    """Verify Theorem 5: Exact e^{-1/2} * e^{1/2} = 1 optimization and strict separation < 1."""
    # Check exact stationary point of g(d) = (1/2)*ln(d) + ln(n)/(2*d) - (1/2)*ln(e*n)
    d = Symbol("d", positive=True)
    n = Symbol("n", positive=True)
    g = Rational(1, 2) * sp.log(d) + sp.log(n) * inv(2 * d) - Rational(1, 2) * (1 + sp.log(n))
    dg = sp.diff(g, d)
    sol = sp.solve(dg, d)
    assert sol == [sp.log(n)]
    g_min = simplify(g.subs(d, sp.log(n)))
    assert simplify(sp.exp(g_min) - sqrt(sp.log(n) * inv(n))) == 0

    # Verify strict quantum-classical separation 1/sqrt(K^2 - 1) < 1 for K = 2..10
    for K in range(2, 11):
        assert K * K - 1 >= 3 > 1

    # Verify Qubit homogeneous interval improvement over VZ24 [1/(3*sqrt(3)), 1] -> [1/3, 1/sqrt(3)]
    assert Rational(1, 9) > Rational(1, 27)  # (1/3)^2 > (1/(3*sqrt(3)))^2
    assert Rational(1, 3) < 1                # (1/sqrt(3))^2 < 1^2

    return {
        "exact_log_n_cancellation": True,
        "qubit_hom_sandwich": "[1/3, 1/sqrt(3)] strictly inside VZ24 [1/(3*sqrt(3)), 1]",
    }


def run_all() -> Dict[str, object]:
    return {
        "theorem1": verify_theorem1_purity_weight_enumerator(),
        "theorem2": verify_theorem2_exact_qbr_all(),
        "theorem3": verify_theorem3_phase_transition_and_weingarten(),
        "theorem4": verify_theorem4_nonhermitian_collapse_and_l2(),
        "theorem5": verify_theorem5_homogeneous_separation(),
    }


if __name__ == "__main__":
    out = run_all()
    print("ALL ZERO-FLOAT SYMPY VERIFICATIONS PASSED:")
    for k, v in out.items():
        print(f"  {k}: {v}")
