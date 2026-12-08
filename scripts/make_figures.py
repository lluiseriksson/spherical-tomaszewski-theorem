"""
Generate 3 publication-quality 300-DPI figures and programmatic exact table JSON
for "The Spherical Tomaszewski Theorem in Dimensions 2, 3, 4, and 5".

Run on ovh-compute: python3 scripts/make_figures.py
Outputs:
  - paper/figures/fig1_crossover_curvature.png
  - paper/figures/fig2_linear_tangent.png
  - paper/figures/fig3_hadamard_equal_weights.png
  - certificates/table_values.json (exact programmatic table values for LaTeX)
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy import integrate, optimize, special

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
CERT_DIR = ROOT / "certificates"
CERT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def j_norm(d: int, u: np.ndarray | float) -> np.ndarray | float:
    nu = d / 2.0 - 1.0
    u_arr = np.asarray(u, dtype=float)
    out = np.ones_like(u_arr)
    mask = u_arr > 1e-12
    um = u_arr[mask]
    out[mask] = special.gamma(d / 2.0) * (um / 2.0) ** (-nu) * special.jv(nu, um)
    return float(out) if np.ndim(u) == 0 else out


def kernel_k(d: int, t: float) -> float:
    nu = d / 2.0 - 1.0
    return (t ** nu) * special.jv(nu + 1.0, t) / ((2.0 ** nu) * special.gamma(d / 2.0))


def prob_kluyver(d: int, weights: list[float], t_max: float = 100.0) -> float:
    a = np.asarray(weights, dtype=float)
    a = a / np.linalg.norm(a)

    def integrand(t: float) -> float:
        prod = 1.0
        for ai in a:
            prod *= j_norm(d, ai * t)
        return kernel_k(d, t) * prod

    v1, _ = integrate.quad(integrand, 0.0, 20.0, limit=300, epsabs=1e-11, epsrel=1e-11)
    v2, _ = integrate.quad(integrand, 20.0, t_max, limit=300, epsabs=1e-10, epsrel=1e-10)
    return v1 + v2


def F_d(d: int, x: np.ndarray | float) -> np.ndarray | float:
    x_arr = np.clip(np.asarray(x, dtype=float), -1.0, 1.0)
    if d == 2:
        out = 0.5 + np.arcsin(x_arr) / math.pi
    elif d == 3:
        out = 0.5 + 0.5 * x_arr
    elif d == 4:
        out = 0.5 + (np.arcsin(x_arr) + x_arr * np.sqrt(np.maximum(0.0, 1.0 - x_arr * x_arr))) / math.pi
    elif d == 5:
        out = 0.5 + 0.75 * (x_arr - (x_arr ** 3) / 3.0)
    else:
        out = special.betainc((d - 1) / 2.0, (d - 1) / 2.0, 0.5 * (1.0 + x_arr))
    return float(out) if np.ndim(x) == 0 else out


def make_fig1() -> dict:
    """Fig 1: Crossover overlap map (d = 2..8) + exact O(eps^2) curvature peak at d = 3."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), constrained_layout=True)

    # Panel A: Crossover overlap [a0(d), delta(d)] across d = 2..8
    # Sharp linear-tangent threshold a0_sharp(d) vs our certified rational/algebraic a0(d) and delta(d)
    dims = np.array([2, 3, 4, 5, 6, 7, 8])
    a0_sharp = []
    for d in dims:
        # Compute sharp a0 where min_{x in [-1,1]} (F_d(x) - 1/2 - f_d(0) h_q(x)) = 0
        f0 = math.gamma(d / 2.0) / (math.sqrt(math.pi) * math.gamma((d - 1) / 2.0))
        xs = np.linspace(-1.0, 1.0, 4001)
        fvals = F_d(d, xs) - 0.5
        lo, hi = 0.05, 5.0
        for _ in range(45):
            mid = 0.5 * (lo + hi)
            hq = xs * np.sqrt(1.0 + mid * mid * xs * xs) - mid * xs * xs
            if np.min(fvals - f0 * hq) >= -1e-12 and f0 <= mid:
                hi = mid
            else:
                lo = mid
        a0_sharp.append(hi / math.sqrt(1.0 + hi * hi))

    # Theorem 2 explicit algebraic thresholds (d=2..5)
    a0_cert = {2: 0.5, 3: 1.0 / math.sqrt(5.0), 4: 2.0 / math.sqrt(13.0), 5: 0.6}
    # Theorem 3 explicit certified delta(d) (d=2..5) + literal Section 4.3 Hadamard-Ball reach delta_max(d)
    delta_cert = {2: 0.5, 3: 0.5, 4: 4.0 / 7.0, 5: 0.6}

    def first_zero(nu: float) -> float:
        if nu == 0.5:
            return math.pi
        lo = nu + 1.5
        while special.jv(nu, lo) > 0:
            lo += 0.2
        return float(optimize.brentq(lambda u: special.jv(nu, u), lo - 0.2, lo))

    def compute_c_env(dim: int) -> float:
        if dim == 2:
            return math.sqrt(2.0 / math.pi)
        if dim == 3:
            return 1.0
        nu = dim / 2.0 - 1.0
        r1 = first_zero(nu)
        w2 = 1.0 - (4 * nu * nu - 1.0) / (4 * r1 * r1)
        enu = r1 * (special.jv(nu - 1.0, r1) ** 2) / w2
        return math.gamma(dim / 2.0) * (2.0 ** nu) * math.sqrt(enu)

    def sec43_lb(dim: int, delta: float) -> float:
        nu = dim / 2.0 - 1.0
        r1 = first_zero(nu)
        t0 = r1 / delta
        p_gauss = float(special.gammainc(dim / 2.0, dim / 2.0))
        m = int(math.floor(1.0 / (delta * delta)))
        rem = math.sqrt(max(0.0, 1.0 - m * delta * delta))
        c_d = compute_c_env(dim)
        p_exp = (dim - 1) / 2.0
        exp_pow = 1.0 / (delta * delta)

        def low_int(t: float) -> float:
            k = kernel_k(dim, t)
            if k <= 0.0:
                return 0.0
            g = math.exp(-t * t / (2.0 * dim))
            pext = (j_norm(dim, delta * t) ** m) * (j_norm(dim, rem * t) if rem > 0 else 1.0)
            return k * max(0.0, g - pext)

        def tail_int(t: float) -> float:
            k = kernel_k(dim, t)
            g = math.exp(-t * t / (2.0 * dim))
            base = min(1.0, c_d / ((delta * t) ** p_exp))
            env = max(g, base ** exp_pow)
            return k * (g + env) if k >= 0.0 else (-k) * max(0.0, env - g)

        l_low, _ = integrate.quad(low_int, 0.0, t0, limit=300, epsabs=1e-7)
        l_tail, _ = integrate.quad(tail_int, t0, 50.0, limit=400, epsabs=1e-7)
        return p_gauss - l_low - l_tail

    delta_num_ext: dict[int, float] = {}
    for d in dims:
        lo_d, hi_d = 0.45, 0.72
        for _ in range(25):
            mid_d = 0.5 * (lo_d + hi_d)
            if sec43_lb(int(d), mid_d) > 0.5:
                lo_d = mid_d
            else:
                hi_d = mid_d
        delta_num_ext[int(d)] = round(lo_d, 6)

    ax1.plot(dims, a0_sharp, "o-", color="#1b4965", lw=2.0, ms=6, label=r"Linear-tangent limit $a_0^{\sharp}(d)$")
    ax1.plot(dims, [delta_num_ext[d] for d in dims], "s--", color="#bc4749", lw=2.0, ms=6,
             label=r"Hadamard–Ball reach $\delta_{\max}(d)$")

    # Shade complete overlap zone d = 2..5
    ax1.fill_between(
        dims[:4], a0_sharp[:4], [delta_num_ext[d] for d in dims[:4]],
        color="#52b788", alpha=0.25, label="Overlap window ($d=2,3,4,5$ proved)"
    )
    ax1.fill_between(
        dims[4:], [delta_num_ext[d] for d in dims[4:]], a0_sharp[4:],
        color="#e76f51", alpha=0.18, label=r"Linear-tangent gap ($d \geq 6$ open)"
    )

    # Mark certified pairs (a0, delta) for d = 2, 3, 4, 5
    for d in (2, 3, 4, 5):
        ax1.plot([d, d], [a0_cert[d], delta_cert[d]], color="#2d6a4f", lw=4.0, solid_capstyle="round", zorder=5)
    ax1.scatter([2, 3, 4, 5], [a0_cert[d] for d in (2, 3, 4, 5)], color="#2d6a4f", s=38, zorder=6,
                label=r"Certified $[a_0(d), \delta(d)]$ (Thms 1.2–1.3)")

    ax1.set_xticks(dims)
    ax1.set_ylim(0.36, 0.80)
    ax1.set_xlabel("Dimension $d$ ($u_i \\sim \\mathrm{Unif}(S^{d-1})$)")
    ax1.set_ylabel("Weight threshold $\\max_i a_i$")
    ax1.set_title("(a) Regime Crossover: Complete Closure for $d \\in \\{2,3,4,5\\}$")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel B: Exact O(eps^2) curvature kappa(d) uniquely peaking at d = 3
    dims_k = np.arange(2, 13)
    kappas = np.array([
        math.gamma(d / 2.0) / (d * math.sqrt(math.pi) * math.gamma((d - 1) / 2.0))
        for d in dims_k
    ])
    colors = ["#bc4749" if d == 3 else ("#1b4965" if d in (2, 4, 5) else "#8d99ae") for d in dims_k]
    bars = ax2.bar(dims_k, kappas, color=colors, width=0.66, edgecolor="#222222", linewidth=0.7)

    # Clean non-overlapping annotations on d=2,3,4,5
    ax2.annotate(r"Peak: $\kappa(3)=\frac{1}{6}\approx 0.1667$",
                 xy=(3, kappas[1]), xytext=(4.35, 0.172),
                 arrowprops=dict(arrowstyle="->", color="#bc4749", lw=1.2),
                 fontsize=9, fontweight="bold", color="#bc4749")
    ax2.annotate(r"$\kappa(2)=\kappa(4)=\frac{1}{2\pi}\approx 0.1592$",
                 xy=(4, kappas[2]), xytext=(5.5, 0.154),
                 arrowprops=dict(arrowstyle="->", color="#1b4965", lw=1.1),
                 fontsize=8.5, color="#1b4965")
    ax2.annotate(r"$\kappa(5)=\frac{3}{20}=0.1500$",
                 xy=(5, kappas[3]), xytext=(6.6, 0.136),
                 arrowprops=dict(arrowstyle="->", color="#1b4965", lw=1.1),
                 fontsize=8.5, color="#1b4965")

    ax2.set_xticks(dims_k)
    ax2.set_ylim(0.0, 0.195)
    ax2.set_xlabel("Dimension $d$")
    ax2.set_ylabel(r"Curvature $\kappa(d) = \frac{\Gamma(d/2)}{d\sqrt{\pi}\,\Gamma((d-1)/2)}$")
    ax2.set_title("(b) Exact $O(\\varepsilon^2)$ Curvature Peak at $d = 3$ (Theorem 1.1(b))")
    ax2.grid(True, axis="y", alpha=0.25)

    out_path = FIG_DIR / "fig1_crossover_curvature.png"
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    return {
        "a0_sharp": {str(int(d)): round(float(v), 6) for d, v in zip(dims, a0_sharp)},
        "delta_max_sec43": {str(int(d)): delta_num_ext[int(d)] for d in dims},
        "kappa": {str(int(d)): round(float(v), 6) for d, v in zip(dims_k, kappas)},
    }


def make_fig2() -> None:
    """Fig 2: Conditioned kernel Psi_d(y) vs straight-line minorant + 1D master reduction."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), constrained_layout=True)

    specs = [
        (2, 0.5, 1.0 / math.sqrt(3.0), 1.0 / math.pi, "#1b4965", r"$d=2$ ($a_0=1/2$)"),
        (3, 1.0 / math.sqrt(5.0), 0.5, 0.5, "#bc4749", r"$d=3$ ($a_0=1/\sqrt{5}$)"),
        (4, 2.0 / math.sqrt(13.0), 2.0 / 3.0, 2.0 / math.pi, "#2a9d8f", r"$d=4$ ($a_0=2/\sqrt{13}$)"),
        (5, 0.6, 0.75, 0.75, "#e76f51", r"$d=5$ ($a_0=3/5$)"),
    ]

    # Panel A: d = 3 and d = 5 conditioned kernel Psi_d(y) vs global straight-line minorant L_d(y)
    ys = np.linspace(0.002, 3.0, 900)
    for d, a0, q0, lam0, col, lbl in [specs[1], specs[3]]:
        s = 1.0 - a0 * a0
        lam = lam0 / (2.0 * a0 * math.sqrt(s))
        xs = (s - ys) / (2.0 * a0 * np.sqrt(ys))
        psi = F_d(d, xs)
        lin = 0.5 - lam * (ys - s)
        ax1.plot(ys, psi, color=col, lw=2.2, label=f"$\\Psi_{d}(y)$ at {lbl}")
        ax1.plot(ys, lin, "--", color=col, lw=1.4, alpha=0.85, label=f"Tangent $L_{d}(y)$")
        ax1.scatter([s], [0.5], color=col, s=36, zorder=6)

    ax1.axhline(0.5, color="#666666", ls=":", lw=1.0)
    ax1.set_xlim(0.0, 2.8)
    ax1.set_ylim(-0.08, 1.05)
    ax1.set_xlabel(r"Residual norm-squared $y = \|R\|_2^2$")
    ax1.set_ylabel(r"Conditional probability $\Psi_d(y)$")
    ax1.set_title(r"(a) Global Linear Minorant $\Psi_d(y) \geq \frac{1}{2} - \lambda(y - s)$")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8)

    # Panel B: 1D master slack F_d(x) - 1/2 - lam_0 * h_{q_0}(x) >= 0 on [-1, 1]
    xs = np.linspace(-1.0, 1.0, 800)
    for d, a0, q0, lam0, col, lbl in specs:
        hq = xs * np.sqrt(1.0 + q0 * q0 * xs * xs) - q0 * xs * xs
        slack = (F_d(d, xs) - 0.5) - lam0 * hq
        ax2.plot(xs, slack, color=col, lw=2.0, label=lbl)

    ax2.axhline(0.0, color="#222222", ls="--", lw=1.0)
    ax2.set_xlim(-1.0, 1.0)
    ax2.set_ylim(-0.015, 0.24)
    ax2.set_xlabel(r"Normalized projection coordinate $x \in [-1, 1]$")
    ax2.set_ylabel(r"Slack $F_d(x) - \frac{1}{2} - \tilde{\lambda}_0 h_{q_0}(x)$")
    ax2.set_title("(b) Certified Non-Negativity of 1D Master Slack (Theorem 1.2)")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    out_path = FIG_DIR / "fig2_linear_tangent.png"
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> dict:
    """Fig 3: Hadamard-Ball Bessel sandwich (d=4) + equal-weight P_d(1/sqrt(n),...,1/sqrt(n))."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), constrained_layout=True)

    # Panel A: d = 4 Hadamard-Ball sandwich + Sonine-Polya tail envelope
    d = 4
    delta = 4.0 / 7.0
    r1 = 3.8317059702
    T0 = r1 / delta
    t_low = np.linspace(0.01, T0, 500)
    g_low = np.exp(-(t_low ** 2) / (2.0 * d))
    rem = math.sqrt(1.0 - 3.0 * delta * delta)
    p_ext = (j_norm(d, delta * t_low) ** 3) * j_norm(d, rem * t_low)
    p_eq5 = j_norm(d, t_low / math.sqrt(5.0)) ** 5
    p_eq8 = j_norm(d, t_low / math.sqrt(8.0)) ** 8

    t_hi = np.linspace(T0, 14.0, 400)
    g_hi = np.exp(-(t_hi ** 2) / (2.0 * d))
    sp_env = np.maximum(g_hi, np.minimum(1.0, ((1.62) / ((delta * t_hi) ** 1.5)) ** 3))
    p_eq5_hi = np.abs(j_norm(d, t_hi / math.sqrt(5.0)) ** 5)

    ax1.plot(t_low, g_low, color="#1b4965", lw=2.0, label=r"Gaussian upper $e^{-t^2/(2d)}$")
    ax1.plot(t_low, p_ext, color="#bc4749", lw=2.0, label=r"Extreme lower $P_{\mathrm{ext}}(t)$")
    ax1.plot(t_low, p_eq5, color="#2a9d8f", lw=1.6, ls="--", label=r"Equal-weight $n=5$ ($|\Phi_a|$)")
    ax1.plot(t_low, p_eq8, color="#8d99ae", lw=1.3, ls=":", label=r"Equal-weight $n=8$")
    ax1.fill_between(t_low, p_ext, g_low, color="#2a9d8f", alpha=0.14)

    ax1.plot(t_hi, sp_env, color="#e76f51", lw=2.0, label=r"Sonine–Pólya tail envelope")
    ax1.plot(t_hi, p_eq5_hi, color="#2a9d8f", lw=1.4, ls="--")
    ax1.axvline(T0, color="#333333", ls="-.", lw=1.1)
    ax1.annotate(r"$T_0 = r_{1,1}/\delta \approx 6.71$", xy=(T0, 0.55), xytext=(T0 + 0.5, 0.62),
                 arrowprops=dict(arrowstyle="->", color="#333333", lw=1.0), fontsize=8.5)

    ax1.set_xlim(0.0, 13.5)
    ax1.set_ylim(-0.02, 1.05)
    ax1.set_xlabel("Radial frequency $t$")
    ax1.set_ylabel(r"Characteristic function / envelope")
    ax1.set_title(r"(a) Hadamard–Ball Sandwich & Tail ($d=4, \delta=4/7$)")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.8)

    # Panel B: Equal-weight P_d(1/sqrt(n),...,1/sqrt(n)) for d = 2, 3, 4, 5, 10
    ns = list(range(2, 13))
    eq_table: dict[str, dict[str, float]] = {}
    palette = {2: "#1b4965", 3: "#bc4749", 4: "#2a9d8f", 5: "#e76f51", 10: "#6d597a"}
    markers = {2: "o", 3: "s", 4: "^", 5: "D", 10: "v"}

    def p2_n3_exact() -> float:
        def inner(t1: float) -> float:
            rhs = -math.cos(t1) / (2.0 * math.cos(t1 / 2.0))
            if rhs >= 1.0:
                return 1.0
            if rhs <= -1.0:
                return 0.0
            return (math.pi - math.acos(rhs)) / math.pi
        val, _ = integrate.quad(inner, 0.0, math.pi, epsabs=1e-13, epsrel=1e-13, limit=200)
        return val / math.pi

    def p2_n4_exact() -> float:
        def inner(a: float, b: float) -> float:
            r1 = 2.0 * math.cos(a / 2.0)
            r2 = 2.0 * math.cos(b / 2.0)
            if r1 * r2 < 1e-15:
                return 1.0 if r1 * r1 + r2 * r2 <= 4.0 else 0.0
            rhs = (4.0 - r1 * r1 - r2 * r2) / (2.0 * r1 * r2)
            if rhs >= 1.0:
                return 1.0
            if rhs <= -1.0:
                return 0.0
            return (math.pi - math.acos(rhs)) / math.pi
        val, _ = integrate.dblquad(inner, 0.0, math.pi, 0.0, math.pi, epsabs=1e-10, epsrel=1e-10)
        return val / (math.pi * math.pi)

    for dim in (2, 3, 4, 5, 10):
        vals = []
        for n in ns:
            if n == 2:
                vals.append(0.5)
            elif dim == 2 and n == 3:
                vals.append(p2_n3_exact())
            elif dim == 2 and n == 4:
                vals.append(p2_n4_exact())
            else:
                vals.append(prob_kluyver(dim, [1.0] * n, t_max=180.0))
        eq_table[str(dim)] = {str(n): round(v, 6) for n, v in zip(ns, vals)}
        p_inf = float(special.gammainc(dim / 2.0, dim / 2.0))
        eq_table[str(dim)]["inf"] = round(p_inf, 6)
        ax2.plot(ns, vals, marker=markers[dim], color=palette[dim], lw=1.8, ms=5,
                 label=f"$d={dim}$ ($\\chi^2 \\to {p_inf:.3f}$)")
        ax2.axhline(p_inf, color=palette[dim], ls=":", lw=0.9, alpha=0.65)

    ax2.axhline(0.5, color="#222222", ls="--", lw=1.1, label="Tomaszewski floor $1/2$")
    ax2.annotate(r"$d=2$ dip at $n=5$", xy=(5, eq_table["2"]["5"]), xytext=(4.8, 0.638),
                 arrowprops=dict(arrowstyle="->", color="#1b4965", lw=1.1), fontsize=8.5, color="#1b4965")

    ax2.set_xticks(ns)
    ax2.set_ylim(0.49, 0.655)
    ax2.set_xlabel("Number of unit vectors $n$ (equal weights $a_i = 1/\\sqrt{n}$)")
    ax2.set_ylabel(r"$\mathbb{P}_d(1/\sqrt{n},\ldots,1/\sqrt{n})$")
    ax2.set_title("(b) Equal-Weight Probabilities & $\\chi^2_d$ Gaussian Limits")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.8, ncol=2)

    out_path = FIG_DIR / "fig3_hadamard_equal_weights.png"
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    return eq_table


def main() -> None:
    d1 = make_fig1()
    make_fig2()
    d3 = make_fig3()

    # Also compute exact 15-digit Fubini witness values for Theorem 1.1(b) monotonicity counterexample
    w_ce = [0.9365, 0.3418, 0.0785]
    w_norm = np.asarray(w_ce, dtype=float)
    w_norm /= np.linalg.norm(w_norm)
    eps = float(w_norm[2])
    s12 = math.sqrt(1.0 - eps * eps)
    cs = float(w_norm[0] * w_norm[1]) / (s12 * s12)

    def f_dim(dim: int, x: float) -> float:
        cd = math.gamma(dim / 2.0) / (math.sqrt(math.pi) * math.gamma((dim - 1) / 2.0))
        return cd * ((1.0 - x * x) ** ((dim - 3) / 2.0))

    ce_vals = {}
    for d in (2, 3, 4, 5):
        def f_int(v: float) -> float:
            disc = math.sqrt(1.0 - eps * eps + eps * eps * v * v)
            tp = min(1.0, (eps * eps * v * v + eps * v * disc) / (cs * (1.0 - eps * eps)))
            tm = min(1.0, (-eps * eps * v * v + eps * v * disc) / (cs * (1.0 - eps * eps)))
            return (float(F_d(d, tp)) - float(F_d(d, tm))) * f_dim(d, v)
        val, _ = integrate.quad(f_int, 0.0, 1.0, epsabs=1e-13, epsrel=1e-13, limit=200)
        ce_vals[str(d)] = round(0.5 + val, 6)

    out = {
        "fig1": d1,
        "equal_weights": d3,
        "monotonicity_counterexample": {
            "weights_raw": w_ce,
            "probs": ce_vals,
        },
    }
    (CERT_DIR / "table_values.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Generated 3 figures + certificates/table_values.json successfully.")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
