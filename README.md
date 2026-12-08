# The Spherical Tomaszewski Theorem in Dimensions 2, 3, 4, and 5

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete self-contained proof, zero-import Lean 4.36.0 formalization (42 constructive theorems, `0 sorry`, `0 Classical.choice`), AST-audited zero-float exact-$\mathbb{Q}$ continuous integral certificates (`C01–C16`), and adversarial test suite proving the **Spherical Tomaszewski Theorem** for i.i.d. uniform unit vectors $u_1, \dots, u_n \sim \mathrm{Unif}(S^{d-1})$ in dimensions $d \in \{2, 3, 4, 5\}$:

$$\mathbb{P}_d(a) \;:=\; \mathbb{P}\!\left(\left\|\sum_{i=1}^n a_i u_i\right\|_2 \le 1\right) \;\ge\; \frac{1}{2} \qquad (\forall\, n \ge 1,\; \forall\, a \in S^{n-1},\; d \in \{2, 3, 4, 5\}),$$

with equality if and only if $|\mathrm{supp}(a)| = 2$.

## Main Results

1. **Theorem 1 (Universal All-$d$ $n=3$ Symmetry, Exact $d=3$ Curvature Peak & Rayleigh–Uniform Identities):**
   - Universal 3-line antithetic proof of $\mathbb{P}_d(a_1, a_2, a_3) \ge \frac{1}{2}$ for **all** $d \ge 1$ (strict for $d \ge 2$, $a_1 a_2 a_3 > 0$).
   - Exact $O(\varepsilon^2)$ local expansion around every $n=2$ extremal $(c, s, 0)$ with curvature $\kappa(d) = \frac{\Gamma(d/2)}{d\sqrt{\pi}\Gamma((d-1)/2)}$, peaking uniquely at $d = 3$ ($\kappa(3) = \frac{1}{6} > \kappa(2) = \kappa(4) = \frac{1}{2\pi} > \kappa(5) = \frac{3}{20}$) and disproving dimensional monotonicity at $d = 2 \to 3$.
   - Exact $d = 3$ Rayleigh–Uniform reduction $\mathbb{P}_3(a) = \mathbb{P}(|\sum a_i U_i| \le 1) - 2 f_S(1)$ yielding closed forms $n=2:\tfrac{1}{2}$, $n=3: 1 - \frac{\sqrt{3}}{4}$, $n=4: \frac{7}{12}$, $n=5: -\frac{53}{24} + \frac{5}{4}\sqrt{5}$, universal all-$d$ Edgeworth skewness matching $\mathbb{P}(\chi^2_d \le d) = \frac{1}{2} + \frac{1}{3\sqrt{\pi d}} + O(d^{-3/2})$, and deterministic-vector failure at $1/4 < 1/2$ (120° Mercedes frame).
2. **Theorem 2 (Exact Linear-Tangent Conditioning for Large Weights $\max_i a_i \ge a_0(d)$):**
   - Exact 1D reduction $F_d(x) - \frac{1}{2} \ge \tilde{\lambda}_0 h_{q_0}(x)$ with strict $q$-monotonicity, proved in 1 to 4 elementary lines for $d=2$ ($a_0 = 1/2$), $d=3$ ($a_0 = 1/\sqrt{5}$), $d=4$ ($a_0 = 2/\sqrt{13}$), and $d=5$ ($a_0 = 3/5$).
3. **Theorem 3 (Hadamard–Ball Radial Fourier–Bessel & Sonine–Pólya Envelope for Small Weights $\max_i a_i \le \delta(d)$):**
   - Universal $n$-independent extreme-point sandwich on $[0, r_{\nu,1}/\delta]$ combined with 2-line Sonine–Pólya oscillator-energy / Cauchy–Schwarz envelopes on $[r_{\nu,1}/\delta, \infty)$, certified via AST-pure exact-$\mathbb{Q}$ interval arithmetic (`C07–C10`) at $\delta(2)=1/2$, $\delta(3)=1/2$, $\delta(4)=4/7$, $\delta(5)=3/5$.
4. **Theorem 4 (Complete Resolution & Strict Uniqueness of Extremizers for $S^1, S^2, S^3, S^4$):**
   - Overlapping regimes $a_0(d) \le \delta(d)$ close the Spherical Tomaszewski Theorem unconditionally in all four dimensions $d \in \{2, 3, 4, 5\}$ (covering all three associative division algebras $\mathbb{C}, \mathbb{R}^3, \mathbb{H}$ plus $S^4$).

## Reproduction

```bash
# 1. Exact-Q zero-float certificates C01-C16 + AST self-audit
python3 scripts/verify_zero_float.py

# 2. Zero-import Lean 4.36.0 kernel (42 theorems, 0 sorry, 0 Classical.choice)
lake build && lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 3. Adversarial test suite
pytest -q tests/test_adversarial.py

# 4. Generate 300-DPI figures & exact table JSON
python3 scripts/make_figures.py

# 5. Compile LaTeX manuscript
bash scripts/build_paper.sh
```
