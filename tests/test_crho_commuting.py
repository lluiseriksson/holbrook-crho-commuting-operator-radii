"""Independent numerical and adversarial verification suite for Cycle #96:
Exact Holbrook-Okubo-Ando C_rho commuting operator-radius constant on (0, 2]
and asymptotic non-commutation for rho > 2.
"""

import ast
import pathlib
import sys
import numpy as np
import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "python"))
import verify_zero_float as vzf  # noqa: E402


# ---------------------------------------------------------------------------
# Independent numerical helpers (completely separate from verify_zero_float.py)
# ---------------------------------------------------------------------------

def exact_params_float(rho: float):
    """Solve (a^2 - 1)^2 = s^2(a^2 + 1) + 2*s*a for a > 1 given rho != 1."""
    s = abs(rho - 1.0)
    assert s > 0.0
    lo, hi = 1.0, max(10.0, 2.0 * s + 5.0)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = (mid * mid - 1.0) ** 2 - s * s * (mid * mid + 1.0) - 2.0 * s * mid
        if val < 0.0:
            lo = mid
        else:
            hi = mid
    a = 0.5 * (lo + hi)
    P = a * a + s * a - 1.0
    Q = a * a + s * a + s * s - 1.0
    r_plus = s * np.sqrt(a * (a + s) / (P * Q))
    mu = np.sqrt(a * (a + s) * Q / P) / (s + 1.0)
    r_minus = mu * r_plus
    c_val = np.sqrt((a + s) * P / (a * Q))
    return a, s, mu, r_plus, r_minus, c_val


def w_rho_numeric(M: np.ndarray, rho: float, n_angles: int = 180) -> float:
    """Compute w_rho(M) for any finite complex matrix M and any rho > 0.
    For 0 < rho < 1, uses Holbrook duality w_rho(M) = ((2 - rho)/rho) * w_{2 - rho}(M).
    """
    if rho < 1.0:
        return ((2.0 - rho) / rho) * w_rho_numeric(M, 2.0 - rho, n_angles=n_angles)
    eig_r = float(np.max(np.abs(np.linalg.eigvals(M))))
    MtM = M.conj().T @ M
    eye = np.eye(M.shape[0], dtype=complex)
    thetas = np.linspace(0.0, 2.0 * np.pi, n_angles, endpoint=False)

    def ok(gamma: float) -> bool:
        if gamma < eig_r - 1e-12:
            return False
        for th in thetas:
            z = np.exp(1j * th)
            H = rho * (gamma ** 2) * eye - (rho - 1.0) * gamma * (z * M + np.conj(z) * M.conj().T) + (rho - 2.0) * MtM
            if np.linalg.eigvalsh(H)[0] < -1e-13:
                return False
        return True

    lo = max(eig_r, 1e-12)
    hi = max(2.0 * float(np.linalg.norm(M, 2)), lo + 0.5)
    while not ok(hi):
        hi *= 2.0
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def build_cycle_ST(L: int, a: float):
    """Finite (L+1)x(L+1) partial-isometry commuting cycle pair (S_L(a), T_L(a))."""
    b = np.sqrt(a * a - 1.0)
    N = L + 1
    S = np.zeros((N, N), dtype=float)
    T = np.zeros((N, N), dtype=float)
    for k in range(1, L):
        S[(k + 1) % L, k] = 1.0
    S[1, 0] = 1.0 / a
    S[1, L] = b / a
    for k in range(L):
        if k != 1:
            T[(k - 1) % L, k] = 1.0
    T[0, 1] = a
    T[L - 1, L] = b
    return S, T


def dual_matrices_numeric(rho: float):
    """Build exact numerical dual matrices (Y_M, Y_s0, Y_sm1, Y_sm2, S_p, S_m1, S_m)
    directly from our closed-form algebraic formulas for any rho in (1, 2].
    """
    a, s, mu, rp, rm, cs = exact_params_float(rho)
    P_s = a * a + s * a - 1.0
    Q_s = a * a + s * a + s * s - 1.0
    kappa = (a * a - 1.0) * ((a + s) ** 2 - 1.0) / (rho * P_s * P_s)
    L0 = (a + s) * P_s / ((2.0 * a + s) * Q_s)
    x0 = np.sqrt(L0)
    t = (
        (s ** 2)
        * (8 * a**3 * s**2 + 6 * a**3 + 8 * a**2 * s**3 + 20 * a**2 * s
           + 17 * a * s**2 - 3 * a + 7 * s**3 - 7 * s)
        / (a * ((a + s) ** 2) * P_s * Q_s)
    )
    g = t * mu
    alpha = 1.0 / (mu * (1.0 - t))
    r2 = rp * rp
    y1 = rm * x0 * (1.0 - t) / (1.0 - r2)
    y3 = y1 * (g - rm * rp)
    c_c = kappa * y1 * rm * x0 / (mu * alpha)
    x1 = x0 * cs * rho * kappa
    x2 = (x0 / cs - x1) / alpha

    P = np.array([[1.0, 0.0, 0.0], [0.0, 0.0, 1.0]])
    C = np.array([[0.0, 1.0, 0.0], [0.0, -1.0 / g, 1.0 / g]])
    xi = np.array([x1, x2, x0, 0.0, 0.0, y1, 0.0, y3])
    Y_M = np.outer(xi, xi)
    Y_sm2 = c_c * np.outer([1.0, g], [1.0, g])
    W00 = np.diag([x0 * x0, 0.0, 0.0])
    W0m = np.outer([x0, 0.0, 0.0], [y1, 0.0, y3])
    Wmm = np.outer([y1, 0.0, y3], [y1, 0.0, y3])
    Wpp = np.outer([x1, x2], [x1, x2])
    Wp0 = np.outer([x1, x2], [x0, 0.0, 0.0])

    Sm = -P.T @ Y_sm2 @ P + (rm ** 2) * (C.T @ Y_sm2 @ C) + kappa * Wmm
    M00 = -(s - 1.0) * x0**2 + 2.0 * s * x0 * y1 - rho * y1**2
    M02 = s * x0 * y3 - rho * y1 * y3
    M22 = c_c - rho * y3**2
    r0 = M00 + alpha * M02
    r2v = M02 + alpha * M22
    denom_b = r0 + alpha * r2v
    Y_sm1 = np.outer([r0, r2v], [r0, r2v]) / denom_b
    Sm1 = -P.T @ Y_sm1 @ P + C.T @ Y_sm2 @ C - (s - 1.0) * W00 + s * (W0m + W0m.T) - rho * Wmm
    E_sc = np.array([[rho * cs**2, -s * cs, 0.0], [-s * cs, s - 1.0, 0.0], [0.0, 0.0, 0.0]])
    Y_s0 = E_sc + C.T @ Y_sm1 @ C - (s - 1.0) * (C.T @ Wpp @ C) - rho * W00 + s * (C.T @ Wp0 + Wp0.T @ C)
    Sp = (1.0 - r2) * Y_s0 - rho * (P.T @ Wpp @ P) + s * rp * (C.T @ Wpp @ P + P.T @ Wpp @ C) - (s - 1.0) * r2 * (C.T @ Wpp @ C)
    return dict(g=g, rp=rp, rm=rm, cs=cs, P=P, C=C, E_sc=E_sc, xi=xi,
                Y_M=Y_M, Y_s0=Y_s0, Y_sm1=Y_sm1, Y_sm2=Y_sm2, Sp=Sp, Sm1=Sm1, Sm=Sm)


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------

def test_zero_float_ast_audit():
    assert vzf.run_ast_audit() == (0, 0, 0)


@pytest.mark.parametrize("rho", [1.05, 1.1, 1.25, 1.5, 1.75, 1.9, 2.0])
def test_dual_psd_and_exact_equations(rho):
    d = dual_matrices_numeric(rho)
    assert 0.0 < d["g"] < 1.0
    assert 0.0 < d["rp"] < 1.0
    assert 0.0 < d["rm"] < 1.0
    for name in ("Y_M", "Y_s0", "Y_sm1", "Y_sm2", "Sp", "Sm1", "Sm"):
        ev = np.linalg.eigvalsh(d[name])
        assert ev[0] >= -1e-12, f"{name} not PSD at rho={rho}: min_ev={ev[0]}"
    # Check rank-2 vs rank-1 boundary at rho = 2
    ev_Ys0 = np.linalg.eigvalsh(d["Y_s0"])
    assert abs(ev_Ys0[0]) < 1e-12
    if rho < 2.0:
        assert ev_Ys0[1] > 1e-5
    else:
        assert abs(ev_Ys0[1]) < 1e-12


@pytest.mark.parametrize("rho", [1.1, 1.25, 1.5, 1.75, 2.0])
def test_hilbert_space_vector_identity_random_commuting_complex_pairs(rho):
    """Directly verify the Hilbert-space SOS identity on random complex commuting
    pairs (S, T) with ||S|| <= 1 and w_rho(T) <= 1, matching LHS == RHS to < 1e-10
    with every single term >= 0!
    """
    rng = np.random.default_rng(int(round(rho * 1000)))
    d = dual_matrices_numeric(rho)
    g, rp, rm, cs = d["g"], d["rp"], d["rm"], d["cs"]
    P, C = d["P"], d["C"]

    for trial in range(4):
        n = 6
        # Build commuting complex pair via polynomial in a random complex matrix A
        A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        A = A / (np.linalg.norm(A, 2) + 0.5)
        S = 0.4 * A + 0.3 * (A @ A) + 0.2 * np.eye(n)
        S = S / max(1.0, float(np.linalg.norm(S, 2)))
        T_raw = 0.5 * A - 0.35 * (A @ A) + 0.15j * (A @ A @ A)
        wT = w_rho_numeric(T_raw, rho, n_angles=72)
        T = T_raw / wT  # exact w_rho(T) == 1
        assert np.linalg.norm(S @ T - T @ S) < 1e-12

        h = rng.normal(size=n) + 1j * rng.normal(size=n)
        h = h / np.linalg.norm(h)
        ST = S @ T
        g_vec = ST @ h
        z_vec = ST @ np.linalg.solve(np.eye(n) - g * ST, h)
        # Verify closure relation ST z = (z - g) / g
        assert np.linalg.norm(ST @ z_vec - (z_vec - g_vec) / g) < 1e-11

        def gram(v0, v1, v2):
            V = np.column_stack([v0, v1, v2])
            return np.real(V.conj().T @ V)

        G0 = gram(h, g_vec, z_vec)
        # Converged geometric sums Sigma_+ and Sigma_-
        Sp_sum = np.zeros((3, 3))
        Sq = S.copy()
        for q in range(1, 140):
            Gq = gram(Sq @ h, Sq @ g_vec, Sq @ z_vec)
            term = (rp ** (2 * (q - 1))) * Gq
            Sp_sum += term
            if np.linalg.norm(term) < 1e-16:
                break
            Sq = Sq @ S

        Gm1 = gram(T @ h, T @ g_vec, T @ z_vec)
        Sm_sum = np.zeros((3, 3))
        Tm = T @ T
        for m in range(2, 160):
            G_m = gram(Tm @ h, Tm @ g_vec, Tm @ z_vec)
            term = (rm ** (2 * (m - 2))) * G_m
            Sm_sum += term
            if np.linalg.norm(term) < 1e-16:
                break
            Tm = Tm @ T

        # Build the 8x8 Parseval matrix M_rho
        B_pp = rho * (P @ Sp_sum @ P.T) - (rho - 1.0) * rp * (C @ Sp_sum @ P.T + P @ Sp_sum @ C.T) + (rho - 2.0) * (C @ (G0 + (rp**2) * Sp_sum) @ C.T)
        B_p0 = -(rho - 1.0) * (C @ G0)
        B_00 = rho * G0 + (rho - 2.0) * Gm1
        B_0m = -(rho - 1.0) * Gm1
        B_mm = rho * (Gm1 + (rm**2) * Sm_sum) - 2.0 * (rho - 1.0) * rm * Sm_sum + (rho - 2.0) * Sm_sum
        Z23 = np.zeros((2, 3))
        M_rho = np.block([[B_pp, B_p0, Z23], [B_p0.T, B_00, B_0m], [Z23.T, B_0m.T, B_mm]])

        lhs = float(np.trace(d["E_sc"] @ G0))
        t_parseval = float(np.trace(d["Y_M"] @ M_rho))
        t_c1 = float(np.trace(d["Y_s0"] @ (G0 - (1.0 - rp**2) * Sp_sum)))
        t_c2 = float(np.trace(d["Y_sm1"] @ (P @ Gm1 @ P.T - C @ G0 @ C.T)))
        t_c3 = float(np.trace(d["Y_sm2"] @ (P @ Sm_sum @ P.T - C @ (Gm1 + (rm**2) * Sm_sum) @ C.T)))
        t_sp = float(np.trace(d["Sp"] @ Sp_sum))
        t_sm1 = float(np.trace(d["Sm1"] @ Gm1))
        t_sm = float(np.trace(d["Sm"] @ Sm_sum))
        rhs = t_parseval + t_c1 + t_c2 + t_c3 + t_sp + t_sm1 + t_sm

        assert abs(lhs - rhs) < 1e-10, f"Identity mismatch: lhs={lhs}, rhs={rhs}"
        for name, val in [("M_rho", t_parseval), ("c1", t_c1), ("c2", t_c2), ("c3", t_c3),
                          ("Sp", t_sp), ("Sm1", t_sm1), ("Sm", t_sm)]:
            assert val >= -1e-13, f"Term {name} negative: {val}"
        assert lhs >= -1e-13


@pytest.mark.parametrize("rho", [0.25, 0.5, 0.75, 1.25, 1.5, 1.75, 2.0])
def test_finite_cycle_exponential_convergence_on_0_2(rho):
    a, s, mu, rp, rm, c_exact = exact_params_float(rho)
    ratios = []
    for L in [4, 8, 16, 28]:
        S, T = build_cycle_ST(L, a)
        assert np.linalg.norm(S @ T - T @ S) < 1e-13
        assert abs(np.linalg.norm(S, 2) - 1.0) < 1e-13
        wT = w_rho_numeric(T, rho, n_angles=72)
        wST = w_rho_numeric(S @ T, rho, n_angles=72)
        ratio = wST / wT
        ratios.append(ratio)
        # Verify exact non-asymptotic Chebyshev lower bound!
        rho_eff = rho if rho >= 1.0 else (2.0 - rho)
        delta_L = (1.0 - rp * rp) * (rp ** (L - 3)) / (1.0 + rp ** (L - 2))
        lb_cheb = c_exact / (1.0 + s * delta_L / (rho_eff * mu))
        assert ratio >= lb_cheb - 1e-8, f"Chebyshev LB violated at rho={rho}, L={L}: {ratio} < {lb_cheb}"
        assert ratio <= c_exact + 1e-8
    assert abs(ratios[-1] - c_exact) < 1e-6


@pytest.mark.parametrize("rho", [3.0, 5.0, 10.0, 25.0])
def test_rho_gt_2_lower_bound_and_asymptotic_noncommutation(rho):
    a, s, mu, rp, rm, c_tree = exact_params_float(rho)
    L = 36
    S, T = build_cycle_ST(L, a)
    assert np.linalg.norm(S @ T - T @ S) < 1e-12
    assert abs(np.linalg.norm(S, 2) - 1.0) < 1e-13
    wT = w_rho_numeric(T, rho, n_angles=72)
    wST = w_rho_numeric(S @ T, rho, n_angles=72)
    # Exact ST value
    assert abs(wST - (rho - 1.0 + a) / rho) < 1e-9
    ratio = wST / wT
    assert abs(ratio - c_tree) < 1e-5
    # Must strictly exceed sqrt(5)/2 for all rho >= 3!
    assert ratio > np.sqrt(5.0) / 2.0 + 0.02
    if rho >= 25.0:
        assert ratio > 1.1545  # approaching 2/sqrt(3) = 1.154700538


def test_circular_unitary_symmetry_and_five_square_sos():
    """Verify U_theta^* T(a) U_theta = e^{i theta} T(a) on truncated tree and 5-square SOS of H_T(0)."""
    for rho in [1.25, 1.5, 2.0, 3.0, 5.0, 10.0]:
        a, s, mu, rp, rm, c_tree = exact_params_float(rho)
        b = np.sqrt(a * a - 1.0)
        M = 12
        # Indices: 0..M-1 -> e_{-M}..e_{-1}; M -> e_0; M+1 -> u_perp; M+2..2M+1 -> e_1..e_M
        N = 2 * M + 2
        T = np.zeros((N, N), dtype=complex)
        for m in range(1, M):
            T[M - m - 1, M - m] = 1.0  # e_{-m} -> e_{-(m+1)}
        T[M - 1, M] = 1.0              # e_0 -> e_{-1}
        T[M - 1, M + 1] = b            # u_perp -> b e_{-1}
        T[M, M + 2] = a                # e_1 -> a e_0
        for n in range(2, M + 1):
            T[M + n, M + n + 1] = 1.0  # e_n -> e_{n-1}

        # Check circular unitary symmetry on interior
        th = 0.73
        diag_u = np.ones(N, dtype=complex)
        for m in range(1, M + 1):
            diag_u[M - m] = np.exp(-1j * m * th)
        diag_u[M] = 1.0
        diag_u[M + 1] = 1.0
        for n in range(1, M + 1):
            diag_u[M + 1 + n] = np.exp(1j * n * th)
        U = np.diag(diag_u)
        assert np.linalg.norm(U.conj().T @ T @ U - np.exp(1j * th) * T) < 1e-13

        # Check H_T(0) >= 0 on truncated tree (exact PSD!)
        H0 = rho * (mu ** 2) * np.eye(N) - s * mu * (T + T.conj().T) + (s - 1.0) * (T.conj().T @ T)
        assert np.linalg.eigvalsh(H0)[0] >= -1e-13


@pytest.mark.parametrize("rho", [0.1, 0.25, 0.5, 0.75, 0.9, 0.99])
def test_pure_commuting_strict_contraction_and_nilpotent_lower_bound(rho):
    """Verify rho <= C_pure(rho) <= rho * C_mix(2 - rho) < 1 for all 0 < rho < 1."""
    _, _, _, _, _, c_dual = exact_params_float(2.0 - rho)
    ub = rho * c_dual
    assert rho < ub < 1.0
    # Nilpotent 4x4 witness S = J_2(rho) (x) I_2, T = I_2 (x) J_2(rho)
    J = np.array([[0.0, rho], [0.0, 0.0]])
    I2 = np.eye(2)
    S = np.kron(J, I2)
    T = np.kron(I2, J)
    assert np.linalg.norm(S @ T - T @ S) == 0.0
    assert abs(w_rho_numeric(S, rho, n_angles=72) - 1.0) < 1e-9
    assert abs(w_rho_numeric(T, rho, n_angles=72) - 1.0) < 1e-9
    assert abs(w_rho_numeric(S @ T, rho, n_angles=72) - rho) < 1e-9


def test_negative_control_noncommuting_violates_C_mix():
    """Negative control: non-commuting pairs violate C_mix(rho) for every rho in (1, 2]."""
    S = np.array([[0.0, 1.0], [0.0, 0.0]])
    for rho in [1.25, 1.5, 2.0]:
        _, _, _, _, _, c_exact = exact_params_float(rho)
        T = np.array([[0.0, 0.0], [rho, 0.0]])  # w_rho(T) == 1, ||S|| == 1
        assert abs(w_rho_numeric(T, rho, n_angles=72) - 1.0) < 1e-9
        # ST = diag(rho, 0), so w_rho(ST) = rho > C_mix(rho)!
        wST = w_rho_numeric(S @ T, rho, n_angles=72)
        assert abs(wST - rho) < 1e-9
        assert wST > c_exact + 0.1


def test_negative_control_rho_2_rigidity_boundary():
    """Negative control: for rho > 2, the 3-block rank-1 dual loses PSD-ness right past rho = 2
    because minor22(Y_s0) and minor22(S_+) carry the exact factor (2 - rho) < 0.
    """
    d = dual_matrices_numeric(2.1)
    assert np.linalg.eigvalsh(d["Y_s0"])[0] < -1e-4
    assert np.linalg.eigvalsh(d["Sp"])[0] < -1e-4
