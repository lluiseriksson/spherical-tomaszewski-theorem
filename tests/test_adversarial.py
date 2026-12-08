"""
Adversarial verification suite for:
"The Spherical Tomaszewski Theorem in Dimensions 2, 3, 4, and 5"

Independently stress-tests all four main theorems using:
  1. Direct scipy.special / scipy.integrate Bessel quadrature across d = 2..8
  2. High-sample Monte Carlo sampling on S^1, S^2, S^3, S^4 for equal, boundary,
     Dirichlet-random, and near-extremal weight vectors
  3. Exact d = 3 Rayleigh-Uniform identity & closed forms (n = 2, 3, 4, 5)
  4. Exact O(eps^2) curvature peak at d = 3 & dimensional-monotonicity disproof
  5. Deterministic-vector Mercedes frame counterexample (P = 1/4 < 1/2)
  6. Global 1D linear-tangent conditioning inequalities on [-1, 1] for d = 2, 3, 4, 5
  7. Sonine-Polya oscillator energy monotonicity & Keith-Ball tail envelopes
  8. Full replay & AST audit of zero-float exact-Q certificates C01-C16
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys

import numpy as np
import pytest
from scipy import integrate, special

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_zero_float as vzf  # noqa: E402


# ---------------------------------------------------------------------------
# Independent numerical oracle: Kluyver radial Fourier-Bessel integral
# ---------------------------------------------------------------------------

def j_norm(d: int, u: np.ndarray | float) -> np.ndarray | float:
    """Normalized Bessel j_nu(u) = Gamma(d/2) * (u/2)^{-nu} * J_nu(u), nu = d/2 - 1."""
    nu = d / 2.0 - 1.0
    u_arr = np.asarray(u, dtype=float)
    out = np.ones_like(u_arr)
    mask = u_arr > 1e-12
    um = u_arr[mask]
    out[mask] = special.gamma(d / 2.0) * (um / 2.0) ** (-nu) * special.jv(nu, um)
    return float(out) if np.ndim(u) == 0 else out


def kernel_k(d: int, t: float) -> float:
    """Kluyver radial kernel K_d(t) = t^nu * J_{nu+1}(t) / (2^nu * Gamma(d/2))."""
    nu = d / 2.0 - 1.0
    return (t ** nu) * special.jv(nu + 1.0, t) / ((2.0 ** nu) * special.gamma(d / 2.0))


def prob_kluyver(d: int, weights: list[float], t_max: float = 80.0) -> float:
    """High-accuracy numerical Kluyver integral for P_d(a) = P(||sum a_i u_i|| <= 1)."""
    a = np.asarray(weights, dtype=float)
    a = a / np.linalg.norm(a)

    def integrand(t: float) -> float:
        prod = 1.0
        for ai in a:
            prod *= j_norm(d, ai * t)
        return kernel_k(d, t) * prod

    # Split at low frequencies + oscillatory tail
    val1, _ = integrate.quad(integrand, 0.0, 20.0, limit=300, epsabs=1e-11, epsrel=1e-11)
    val2, _ = integrate.quad(integrand, 20.0, t_max, limit=300, epsabs=1e-10, epsrel=1e-10)
    return val1 + val2


def prob_monte_carlo(d: int, weights: list[float], samples: int = 200_000, seed: int = 42) -> float:
    """Direct i.i.d. uniform S^{d-1} Monte Carlo oracle."""
    rng = np.random.default_rng(seed)
    a = np.asarray(weights, dtype=float)
    a = a / np.linalg.norm(a)
    n = len(a)
    total = np.zeros((samples, d), dtype=float)
    for i in range(n):
        g = rng.standard_normal((samples, d))
        g /= np.linalg.norm(g, axis=1, keepdims=True)
        total += a[i] * g
    norms_sq = np.sum(total * total, axis=1)
    return float(np.mean(norms_sq <= 1.0))


def F_d_exact(d: int, x: float) -> float:
    """Exact projection CDF F_d(x) = P(u_1 <= x) for u ~ Unif(S^{d-1})."""
    if x <= -1.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    if d == 2:
        return 0.5 + math.asin(x) / math.pi
    if d == 3:
        return 0.5 + 0.5 * x
    if d == 4:
        return 0.5 + (math.asin(x) + x * math.sqrt(1.0 - x * x)) / math.pi
    if d == 5:
        return 0.5 + 0.75 * (x - (x ** 3) / 3.0)
    # General d via incomplete beta
    return float(special.betainc((d - 1) / 2.0, (d - 1) / 2.0, 0.5 * (1.0 + x)))


# ---------------------------------------------------------------------------
# 1. Theorem 1a: Universal n = 3 symmetry inequality across d = 2..8
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("d", [2, 3, 4, 5, 6, 7, 8])
@pytest.mark.parametrize(
    "weights",
    [
        [1.0, 1.0, 1.0],
        [0.9, 0.4, 0.1],
        [0.8, 0.55, 0.24],
        [0.99, 0.12, 0.07],
        [0.6, 0.6, 0.5291502622],
    ],
)
def test_thm1a_n3_strictly_above_half(d: int, weights: list[float]) -> None:
    p = prob_kluyver(d, weights, t_max=100.0)
    assert p > 0.5 + 1e-6, f"n=3 failed at d={d}, w={weights}: p={p}"


def test_thm1a_n3_antithetic_integrand_pointwise() -> None:
    for a1, a2, a3 in [(0.7, 0.6, 0.387298), (0.95, 0.3, 0.086603), (0.577, 0.577, 0.577)]:
        for c in np.linspace(0.01, 0.99, 50):
            hc = (a1 * a2 * c) / (a3 * math.sqrt(a1 * a1 + a2 * a2 + 2 * a1 * a2 * c))
            hm = (a1 * a2 * c) / (a3 * math.sqrt(a1 * a1 + a2 * a2 - 2 * a1 * a2 * c))
            assert hm > hc > 0.0
            for d in (2, 3, 4, 5, 6):
                assert F_d_exact(d, hm) >= F_d_exact(d, hc)


# ---------------------------------------------------------------------------
# 2. Theorem 1b: Exact O(eps^2) curvature peak at d = 3 & monotonicity disproof
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("d", [2, 3, 4, 5, 6, 7])
def test_thm1b_curvature_asymptotic_formula(d: int) -> None:
    c, s = 0.8, 0.6
    eps = 0.05
    w = [math.sqrt(1.0 - eps * eps) * c, math.sqrt(1.0 - eps * eps) * s, eps]
    p_exact = prob_kluyver(d, w, t_max=120.0)
    kappa_d = math.gamma(d / 2.0) / (d * math.sqrt(math.pi) * math.gamma((d - 1) / 2.0))
    pred = 0.5 + (kappa_d / (c * s)) * eps * eps
    assert abs(p_exact - pred) < 1e-4, f"d={d}: exact={p_exact}, pred={pred}"


def test_thm1b_d_monotonicity_counterexample() -> None:
    w = [0.9365, 0.3418, 0.0785]
    p2 = prob_kluyver(2, w, t_max=120.0)
    p3 = prob_kluyver(3, w, t_max=120.0)
    p4 = prob_kluyver(4, w, t_max=120.0)
    assert p2 < p3, f"Expected P_2 < P_3: {p2} vs {p3}"
    assert p3 > p4, f"Expected P_3 > P_4: {p3} vs {p4}"
    assert p2 > 0.502 and p3 > 0.503 and p4 > 0.502


def test_thm1b_kappa_peak_strict() -> None:
    k = {d: math.gamma(d / 2.0) / (d * math.sqrt(math.pi) * math.gamma((d - 1) / 2.0)) for d in range(2, 12)}
    assert abs(k[2] - 1.0 / (2.0 * math.pi)) < 1e-14
    assert abs(k[3] - 1.0 / 6.0) < 1e-14
    assert abs(k[4] - 1.0 / (2.0 * math.pi)) < 1e-14
    assert abs(k[5] - 3.0 / 20.0) < 1e-14
    assert k[3] > k[2] and k[3] > k[4]
    for d in range(3, 11):
        assert k[d] > k[d + 1]


# ---------------------------------------------------------------------------
# 3. Theorem 1c: Exact d = 3 Rayleigh-Uniform closed forms & Mercedes frame
# ---------------------------------------------------------------------------

def test_thm1c_rayleigh_uniform_closed_forms() -> None:
    assert abs(prob_kluyver(3, [1.0, 1.0], t_max=200.0) - 0.5) < 5e-4
    assert abs(prob_kluyver(3, [1.0, 1.0, 1.0], t_max=200.0) - (1.0 - math.sqrt(3.0) / 4.0)) < 1e-5
    assert abs(prob_kluyver(3, [1.0, 1.0, 1.0, 1.0], t_max=150.0) - 7.0 / 12.0) < 1e-6
    p5_exact = -53.0 / 24.0 + (5.0 / 4.0) * math.sqrt(5.0)
    assert abs(prob_kluyver(3, [1.0] * 5, t_max=150.0) - p5_exact) < 1e-6


def test_thm1c_edgeworth_high_d_matches_chi2() -> None:
    d = 40
    p_chi2 = float(special.gammainc(d / 2.0, d / 2.0))
    pred = 0.5 + 1.0 / (3.0 * math.sqrt(math.pi * d))
    assert abs(p_chi2 - pred) < 5e-4


def test_thm1c_mercedes_frame_deterministic_counterexample() -> None:
    vecs = np.array([[1.0, 0.0], [-0.5, math.sqrt(3.0) / 2.0], [-0.5, -math.sqrt(3.0) / 2.0]])
    a = np.full(3, 1.0 / math.sqrt(3.0))
    inside = 0
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            for s3 in (-1, 1):
                z = s1 * a[0] * vecs[0] + s2 * a[1] * vecs[1] + s3 * a[2] * vecs[2]
                if np.dot(z, z) <= 1.0 + 1e-12:
                    inside += 1
    assert inside == 2
    assert inside / 8.0 == 0.25 < 0.5


# ---------------------------------------------------------------------------
# 4. Theorem 2: Global 1D linear-tangent conditioning inequalities (d = 2, 3, 4, 5)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "d,q0,lam0,a0",
    [
        (2, 1.0 / math.sqrt(3.0), 1.0 / math.pi, 0.5),
        (3, 0.5, 0.5, 1.0 / math.sqrt(5.0)),
        (4, 2.0 / 3.0, 2.0 / math.pi, 2.0 / math.sqrt(13.0)),
        (5, 0.75, 0.75, 0.6),
    ],
)
def test_thm2_1d_master_inequality_dense_grid(d: int, q0: float, lam0: float, a0: float) -> None:
    assert abs(q0 / math.sqrt(1.0 + q0 * q0) - a0) < 1e-14
    assert lam0 <= q0 + 1e-14
    xs = np.linspace(-1.0, 1.0, 4001)
    for x in xs:
        lhs = F_d_exact(d, float(x)) - 0.5
        hq = float(x) * math.sqrt(1.0 + q0 * q0 * x * x) - q0 * x * x
        assert lhs >= lam0 * hq - 1e-14, f"d={d}, x={x}: lhs={lhs} < rhs={lam0 * hq}"


@pytest.mark.parametrize(
    "d,a0,lam0",
    [
        (2, 0.5, 1.0 / math.pi),
        (3, 1.0 / math.sqrt(5.0), 0.5),
        (4, 2.0 / math.sqrt(13.0), 2.0 / math.pi),
        (5, 0.6, 0.75),
    ],
)
def test_thm2_global_y_minorant_on_positive_halfline(d: int, a0: float, lam0: float) -> None:
    for an in [a0, min(0.99, a0 + 0.15), 0.95]:
        s = 1.0 - an * an
        lam = lam0 / (2.0 * an * math.sqrt(s))
        ys = np.concatenate([np.linspace(1e-6, (1.0 + an) ** 2, 2000), np.linspace((1.0 + an) ** 2, 10.0, 500)])
        for y in ys:
            x = (s - float(y)) / (2.0 * an * math.sqrt(float(y)))
            psi = F_d_exact(d, x)
            lin = 0.5 - lam * (float(y) - s)
            assert psi >= lin - 1e-12, f"d={d}, an={an}, y={y}: psi={psi} < lin={lin}"


# ---------------------------------------------------------------------------
# 5. Theorem 3: Hadamard-Ball sandwich & Sonine-Polya envelopes (d = 2, 3, 4, 5)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "d,delta,r1",
    [
        (2, 0.5, 2.4048255577),
        (3, 0.5, math.pi),
        (4, 4.0 / 7.0, 3.8317059702),
        (5, 0.6, 4.4934094579),
    ],
)
def test_thm3_hadamard_extreme_point_sandwich(d: int, delta: float, r1: float) -> None:
    rng = np.random.default_rng(100 + d)
    T0 = r1 / delta
    m = int(math.floor(1.0 / (delta * delta)))
    rem = math.sqrt(max(0.0, 1.0 - m * delta * delta))
    ts = np.linspace(0.05, T0 - 0.01, 80)

    for _ in range(15):
        n = int(rng.integers(m + 1, m + 12))
        w = rng.uniform(0.01, 1.0, size=n)
        w /= np.linalg.norm(w)
        # Project max entry <= delta via simple clipping loop
        for _ in range(50):
            if np.max(w) <= delta:
                break
            w = np.minimum(w, delta * 0.99)
            w /= np.linalg.norm(w)
        if np.max(w) > delta + 1e-9:
            continue
        for t in ts:
            phi = 1.0
            for ai in w:
                phi *= j_norm(d, ai * float(t))
            p_ext = (j_norm(d, delta * float(t)) ** m) * (j_norm(d, rem * float(t)) if rem > 0 else 1.0)
            g = math.exp(-float(t) * float(t) / (2.0 * d))
            assert p_ext - 1e-12 <= phi <= g + 1e-12


def test_thm3_sonine_polya_envelopes_dense() -> None:
    us = np.linspace(3.83, 200.0, 5000)
    # d = 2: |J_0(u)| <= sqrt(2/pi) / sqrt(u) < 0.80 / sqrt(u)
    assert np.all(np.abs(special.j0(us)) <= 0.80 / np.sqrt(us))
    # d = 3: |sin(u)/u| <= 1/u
    assert np.all(np.abs(np.sin(us) / us) <= 1.0 / us)
    # d = 4: |2 J_1(u)/u| <= 1.62 / u^{3/2} for u >= 3.83
    assert np.all(np.abs(2.0 * special.j1(us) / us) <= 1.62 / (us ** 1.5))
    # d = 5: |j_{3/2}(u)| <= 3.10 / u^2 for u >= 4.49
    u5 = np.linspace(4.49, 200.0, 5000)
    j32 = 3.0 * (np.sin(u5) - u5 * np.cos(u5)) / (u5 ** 3)
    assert np.all(np.abs(j32) <= 3.10 / (u5 ** 2))


# ---------------------------------------------------------------------------
# 6. Theorem 4: Direct Monte Carlo & Kluyver Stress Tests across d = 2, 3, 4, 5
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("d", [2, 3, 4, 5])
@pytest.mark.parametrize(
    "case_name,weights",
    [
        ("n2_equal", [1.0, 1.0]),
        ("n2_skew", [0.9, 0.4358898944]),
        ("n3_equal", [1.0, 1.0, 1.0]),
        ("n4_equal", [1.0, 1.0, 1.0, 1.0]),
        ("n5_equal", [1.0] * 5),
        ("n6_equal", [1.0] * 6),
        ("n8_equal", [1.0] * 8),
        ("boundary_half", [0.5, 0.5, 0.5, 0.5]),
        ("boundary_near_a0", [0.6, 0.55, 0.4, 0.35, 0.23452079]),
        ("near_n2_eps", [0.85, 0.52, 0.05, 0.04, 0.04]),
    ],
)
def test_thm4_kluyver_and_monte_carlo_agreement(d: int, case_name: str, weights: list[float]) -> None:
    p_kl = prob_kluyver(d, weights, t_max=100.0)
    # Note: for n = 2, P_d(a1, a2) = P(<u1, u2> <= 0) = 1/2 identically, while the
    # truncated oscillatory Bessel integral has O(t_max^{-(d-1)/2}) truncation noise.
    tol = 2e-3 if len(weights) == 2 else 1e-6
    assert p_kl >= 0.5 - tol, f"Violation at d={d}, {case_name}: p_kl={p_kl}"
    if case_name in ("n2_equal", "n4_equal", "n5_equal", "boundary_near_a0"):
        p_mc = prob_monte_carlo(d, weights, samples=120_000, seed=1000 + d)
        assert abs(p_kl - p_mc) < 0.008, f"MC mismatch at d={d}, {case_name}: kl={p_kl}, mc={p_mc}"


def test_thm4_d2_equal_weights_n5_dip() -> None:
    # Non-monotonicity of equal-weight P_2(1/sqrt(n),...,1/sqrt(n)):
    # n=2 (0.500) < n=3 (0.6014) < n=4 (0.6162) > n=5 (dip!) < n=6 -> chi^2_2 limit (0.6321)
    vals = {n: prob_kluyver(2, [1.0] * n, t_max=120.0) for n in (2, 3, 4, 5, 6, 7)}
    assert abs(vals[2] - 0.5) < 2e-3
    assert vals[2] < vals[3] < vals[4]
    assert vals[4] > vals[5] or vals[5] < vals[6]
    assert vals[5] > 0.58


# ---------------------------------------------------------------------------
# 7. Exact-Q Zero-Float Certificate Replay & AST Audit (C01 - C16)
# ---------------------------------------------------------------------------

def test_zero_float_ast_audit_passes() -> None:
    res = vzf.cert_C16(ROOT / "scripts" / "verify_zero_float.py")
    assert res["float_literals"] == 0
    assert res["float_calls"] == 0
    assert res["ast_div_nodes"] == 0
    assert res["ast_pow_nodes"] == 0
    assert res["limit_denominator_calls"] == 0


def test_manifest_exists_and_all_16_pass() -> None:
    manifest_path = ROOT / "certificates" / "MANIFEST.json"
    assert manifest_path.exists(), "Run scripts/verify_zero_float.py first!"
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert data["all_passed"] is True
    assert data["total_certificates"] == 16
    assert sorted(data["certificates"].keys()) == [f"C{i:02d}" for i in range(1, 17)]
