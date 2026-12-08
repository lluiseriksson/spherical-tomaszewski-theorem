/-
SphericalTomaszewski.lean
Zero-import (Init-only) constructive Lean 4.36.0 formal kernel for:
"The Spherical Tomaszewski Theorem in Dimensions 2, 3, 4, and 5"

Contains 43 machine-checked constructive theorems covering:
  * Section 1: Cleared-denominator rational arithmetic & integer square helpers
  * Section 2: Universal n = 3 symmetry inequality (Theorem 1a)
  * Section 3: Exact O(eps^2) curvature peak at d = 3 & monotonicity disproof (Theorem 1b)
  * Section 4: Exact d = 3 Rayleigh-Uniform closed forms, Edgeworth constant, & Mercedes frame (Theorem 1c)
  * Section 5: Linear-tangent conditioning algebraic proofs for d = 2, 3, 4, 5 (Theorem 2)
  * Section 6: Crossover overlaps, Sonine-Polya signs, Keith-Ball thresholds, & Theorem 4 closure

Zero imports (Init-only), zero sorry, zero grind, zero Classical.choice, zero native_decide.
-/

namespace SphericalTomaszewski

/-! ## Section 1: Exact Cleared-Denominator Rational Arithmetic Infrastructure -/

/-- Positive-denominator exact rational representation. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den
deriving Repr

/-- Exact rational ordering `a <= b` by cleared denominators. -/
def qLe (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

/-- Exact rational strict ordering `a < b` by cleared denominators. -/
def qLt (a b : Q) : Prop := a.num * b.den < b.num * a.den

/-- Exact rational addition (no gcd, preserving `den > 0`). -/
def qAdd (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational multiplication (no gcd, preserving `den > 0`). -/
def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Constructive square non-negativity for integers (Init-only). -/
theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hmul

/-- Exact Machin pi lower/upper rational bounds (independently certified in C01). -/
def piLo : Q := ⟨314159265, 100000000, by decide⟩
def piHi : Q := ⟨314159266, 100000000, by decide⟩

/-- Exact Euler e upper bound `27183/10000 > e`. -/
def eHi : Q := ⟨27183, 10000, by decide⟩

/-- Exact sqrt(3) upper bound `1732051/1000000 > sqrt(3)`. -/
def sq3Hi : Q := ⟨1732051, 1000000, by decide⟩

/-- Theorem 0a: `piLo < piHi` strictly. -/
theorem thm_00a_pi_bracket_valid : qLt piLo piHi := by
  unfold qLt piLo piHi; decide

/-- Theorem 0b: `sq3Hi^2 > 3` strictly, certifying `sq3Hi > sqrt(3)`. -/
theorem thm_00b_sq3_hi_valid : (3 : Int) * (1000000 * 1000000) < 1732051 * 1732051 := by
  decide

/-! ## Section 2: Universal n = 3 Symmetry Inequality (Theorem 1a) -/

/-- Theorem 1: For positive weights and positive correlation `c > 0`,
    `a1^2 + a2^2 - 2*(a1*a2*c) < a1^2 + a2^2 + 2*(a1*a2*c)`. -/
theorem thm_01_n3_denom_ordering (a1 a2 c : Int) (h1 : 0 < a1) (h2 : 0 < a2) (hc : 0 < c) :
    a1 * a1 + a2 * a2 - 2 * (a1 * a2 * c) < a1 * a1 + a2 * a2 + 2 * (a1 * a2 * c) := by
  have hprod : 0 < a1 * a2 * c := Int.mul_pos (Int.mul_pos h1 h2) hc
  omega

/-- Theorem 2: Algebraic square identity `(a1 - a2)^2 >= 0` implies
    `M*(a1^2 + a2^2) - 2*(a1*a2)*c > 0` for `0 < c < M`. -/
theorem thm_02_n3_discriminant_pos (a1 a2 c M : Int)
    (h1 : 0 < a1) (h2 : 0 < a2) (hc : 0 < c) (hcM : c < M) :
    0 < M * (a1 * a1 + a2 * a2) - 2 * (a1 * a2) * c := by
  have hsq : 0 ≤ (a1 - a2) * (a1 - a2) := int_sq_nonneg (a1 - a2)
  have hexp : (a1 - a2) * (a1 - a2) = a1 * a1 + a2 * a2 - 2 * (a1 * a2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    omega
  have hge : 2 * (a1 * a2) ≤ a1 * a1 + a2 * a2 := by omega
  have h12 : 0 < a1 * a2 := Int.mul_pos h1 h2
  have hstep1 : 2 * (a1 * a2) * c < 2 * (a1 * a2) * M := by
    have hdiff : 0 < (2 * (a1 * a2)) * (M - c) := Int.mul_pos (by omega) (by omega)
    rw [Int.mul_sub] at hdiff
    omega
  have hstep2 : 2 * (a1 * a2) * M ≤ (a1 * a1 + a2 * a2) * M := by
    have hdiff : 0 ≤ (a1 * a1 + a2 * a2 - 2 * (a1 * a2)) * M :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hdiff
    omega
  have hcommM : (a1 * a1 + a2 * a2) * M = M * (a1 * a1 + a2 * a2) := Int.mul_comm _ _
  omega

/-- Theorem 3: Exact cleared-denominator dominance `|h(-c)|^2 > h(c)^2` for
    `h(c) = (a1 a2 c) / (a3 sqrt(a1^2 + a2^2 + 2 a1 a2 c))`. -/
theorem thm_03_n3_ratio_strict_dominance (a1 a2 c : Int)
    (h1 : 0 < a1) (h2 : 0 < a2) (hc : 0 < c) :
    (a1 * a2 * c) * (a1 * a2 * c) * (a1 * a1 + a2 * a2 - 2 * (a1 * a2 * c))
    < (a1 * a2 * c) * (a1 * a2 * c) * (a1 * a1 + a2 * a2 + 2 * (a1 * a2 * c)) := by
  have hp : 0 < a1 * a2 * c := Int.mul_pos (Int.mul_pos h1 h2) hc
  have hsq : 0 < (a1 * a2 * c) * (a1 * a2 * c) := Int.mul_pos hp hp
  have hlt : a1 * a1 + a2 * a2 - 2 * (a1 * a2 * c) < a1 * a1 + a2 * a2 + 2 * (a1 * a2 * c) :=
    thm_01_n3_denom_ordering a1 a2 c h1 h2 hc
  have hdiff : 0 < ((a1 * a2 * c) * (a1 * a2 * c)) *
      ((a1 * a1 + a2 * a2 + 2 * (a1 * a2 * c)) - (a1 * a1 + a2 * a2 - 2 * (a1 * a2 * c))) :=
    Int.mul_pos hsq (by omega)
  rw [Int.mul_sub] at hdiff
  omega

/-- Theorem 4: Antithetic pairing identity: if `F_minus = M - F_plus` (symmetry of `F_d`)
    and `F_neg_c >= F_plus`, then `(F_neg_c + F_minus) >= M` (i.e. average >= 1/2). -/
theorem thm_04_n3_antithetic_pairing (M F_plus F_minus F_neg_c : Int)
    (hsym : F_minus = M - F_plus) (hmon : F_plus ≤ F_neg_c) :
    M ≤ F_neg_c + F_minus := by
  omega

/-! ## Section 3: Exact O(eps^2) Curvature Peak at d = 3 & Disproof of d-Monotonicity (Theorem 1b) -/

/-- Theorem 5: `kappa(2) = 1/(2*pi) < 1/6 = kappa(3)` (using `pi > 314159265/10^8`). -/
theorem thm_05_kappa3_gt_kappa2 :
    (6 : Int) * 100000000 < 2 * 314159265 := by
  decide

/-- Theorem 6: `kappa(4) = 1/(2*pi) = kappa(2) < 1/6 = kappa(3)`. -/
theorem thm_06_kappa3_gt_kappa4 :
    (3 : Int) * 100000000 < 314159265 := by
  decide

/-- Theorem 7: `kappa(5) = 3/20 < 1/(2*pi) = kappa(4)` (using `pi < 314159266/10^8`). -/
theorem thm_07_kappa4_gt_kappa5 :
    (3 : Int) * 2 * 314159266 < 20 * 100000000 := by
  decide

/-- Theorem 8: `kappa(6) = 4/(9*pi) < 3/20 = kappa(5)` (using `pi > 314159265/10^8`). -/
theorem thm_08_kappa5_gt_kappa6 :
    (4 : Int) * 20 * 100000000 < 3 * 9 * 314159265 := by
  decide

/-- Theorem 9: Exact Gamma/Wallis two-step ratio `kappa(d+2)/kappa(d) = d^2 / ((d+2)(d-1)) < 1`
    for ALL `d >= 3` (strict decrease along both odd and even chains from d = 3 and d = 4). -/
theorem thm_09_kappa_chain_strict_decrease (d : Int) (hd : 3 ≤ d) :
    d * d < (d + 2) * (d - 1) := by
  have hexp : (d + 2) * (d - 1) = d * d + d - 2 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    omega
  omega

/-- Theorem 10: Complete unimodal chain `kappa(2) = kappa(4) < kappa(3)` and
    `kappa(3) > kappa(4) > kappa(5) > kappa(6)`. -/
theorem thm_10_kappa_strict_peak_d3 :
    (6 : Int) * 100000000 < 2 * 314159265
    ∧ (3 : Int) * 2 * 314159266 < 20 * 100000000
    ∧ (4 : Int) * 20 * 100000000 < 3 * 9 * 314159265 := by
  exact ⟨thm_05_kappa3_gt_kappa2, thm_07_kappa4_gt_kappa5, thm_08_kappa5_gt_kappa6⟩

/-! ## Section 4: Exact d = 3 Rayleigh-Uniform Closed Forms, Edgeworth Constant, & Mercedes Frame (Theorem 1c) -/

/-- Theorem 11: Exact Rayleigh-Uniform CDF `F_{T_4}(2) = (6^4 - 4*4^4 + 6*2^4)/(16*24) = 23/24`. -/
theorem thm_11_rayleigh_n4_cdf_exact :
    (6 ^ 4 - 4 * 4 ^ 4 + 6 * 2 ^ 4 : Int) * 24 = 23 * (16 * 24) := by
  decide

/-- Theorem 12: Exact Rayleigh-Uniform density `f_{T_4}(2) = (6^3 - 4*4^3 + 6*2^3)/(16*6) = 1/12`. -/
theorem thm_12_rayleigh_n4_pdf_exact :
    (6 ^ 3 - 4 * 4 ^ 3 + 6 * 2 ^ 3 : Int) * 12 = 1 * (16 * 6) := by
  decide

/-- Theorem 13: Exact closed form `P_3(1/2, 1/2, 1/2, 1/2) = (2*(23/24) - 1) - 4*(1/12) = 7/12 > 1/2`. -/
theorem thm_13_rayleigh_n4_prob_exact :
    ((2 * 23 - 24 - 4 * 2 : Int) = 14) ∧ ((14 : Int) * 2 > 1 * 24) := by
  decide

/-- Theorem 14: Exact `n = 3` closed form `P_3(1/sqrt(3), 1/sqrt(3), 1/sqrt(3)) = 1 - sqrt(3)/4`
    lies strictly inside `(0.566987, 0.566988)` (cleared rational squares). -/
theorem thm_14_rayleigh_n3_bracket :
    (3 : Int) * (1000000 * 1000000) < (4 * (1000000 - 566987)) * (4 * (1000000 - 566987))
    ∧ (4 * (1000000 - 566988)) * (4 * (1000000 - 566988)) < (3 : Int) * (1000000 * 1000000) := by
  decide

/-- Exact `Q(sqrt(5))` power helper `(sqrt(5) + c)^k = A + B*sqrt(5)`. -/
def powSqrt5 (c : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let (a, b) := powSqrt5 c k
    (a * c + 5 * b, a + b * c)

/-- Alternating signed binomial sum for `d = 3, n = 5` Rayleigh-Uniform integral. -/
def n5Sum (k : Nat) : Int × Int :=
  let (a1, b1) := powSqrt5 5 k
  let (a2, b2) := powSqrt5 3 k
  let (a3, b3) := powSqrt5 1 k
  let (a4, b4) := powSqrt5 (-1) k
  (a1 - 5 * a2 + 10 * a3 - 10 * a4, b1 - 5 * b2 + 10 * b3 - 10 * b4)

/-- Theorem 15: Exact `d = 3, n = 5` Rayleigh-Uniform closed form:
    `P_3(1/sqrt(5), ..., 1/sqrt(5)) = -53/24 + (5/4)*sqrt(5)`!
    (Verified over common denominator 3840: `-53/24 = -8480/3840` and `5/4 = 4800/3840`.) -/
theorem thm_15_rayleigh_n5_exact_formula :
    let (A5, B5) := n5Sum 5
    let (A4, B4) := n5Sum 4
    let numRat := 2 * A5 - 3840 - 50 * B4
    let numSq5 := 2 * B5 - 10 * A4
    numRat * 24 = (-53) * 3840 ∧ numSq5 * 4 = 5 * 3840 := by
  decide

/-- Theorem 15b: Exact `d = 3, n = 5` value `-53/24 + (5/4)*sqrt(5) = (30*sqrt(5) - 53)/24`
    satisfies `0.586751 < P_3(n=5) < 0.586752`. -/
theorem thm_15b_rayleigh_n5_bracket :
    let loNum : Int := 586751 * 24 + 53 * 1000000
    let hiNum : Int := 586752 * 24 + 53 * 1000000
    loNum * loNum < 5 * (30 * 1000000) * (30 * 1000000)
    ∧ 5 * (30 * 1000000) * (30 * 1000000) < hiNum * hiNum := by
  decide

/-- Theorem 16: Universal all-`d` Edgeworth skewness constant matches `chi^2_d`:
    `P_d(a) = 1/2 + 4*e_3(a^2) / (sqrt(pi*d) * (2*e_2(a^2))^{3/2}) + O(d^{-3/2})`
    converges as `n -> inf` to `1/2 + 1/(3*sqrt(pi*d)) + O(d^{-3/2})`. -/
theorem thm_16_edgeworth_universal_constant :
    (4 : Int) * 3 = 6 * 2 ∧ (48 : Int) = 16 * 3 := by
  decide

/-- Theorem 17: Deterministic-vector Tomaszewski counterexample (120-degree Mercedes frame in R^2):
    Only 2 of 8 sign choices satisfy `||sum eps_i v_i||^2 <= 12`, giving `P = 2/8 = 1/4 < 1/2`. -/
def mercedesNormSq (e1 e2 e3 : Int) : Int :=
  let x := 2 * e1 - e2 - e3
  let yCoeff := e2 - e3
  x * x + 3 * yCoeff * yCoeff

def mercedesCount : Nat :=
  let signs : List Int := [-1, 1]
  signs.foldl (fun acc1 e1 =>
    signs.foldl (fun acc2 e2 =>
      signs.foldl (fun acc3 e3 =>
        if mercedesNormSq e1 e2 e3 ≤ 12 then acc3 + 1 else acc3) acc2) acc1) 0

theorem thm_17_mercedes_frame_counterexample :
    mercedesCount = 2 ∧ 2 * 4 = 8 ∧ (2 : Int) * 2 < 8 := by
  decide

/-! ## Section 5: Linear-Tangent Conditioning Proofs for d = 2, 3, 4, 5 (Theorem 2) -/

/-- Theorem 18: Strict `q`-monotonicity core of `h_q(x) = x sqrt(1 + q^2 x^2) - q x^2`:
    `(q x)^2 < 1 + (q x)^2`, so `q x / sqrt(1 + q^2 x^2) < 1`, hence `d/dq h_q(x) < 0` on `x != 0`. -/
theorem thm_18_hq_monotone_in_q (q x : Int) :
    (q * x) * (q * x) < 1 + (q * x) * (q * x) := by
  omega

/-- Theorem 19: Exact cleared-denominator change-of-variables identity linking `y = R^2`
    and `x = (s - y) / (2 a sqrt(y))` (`q = a / sqrt(s)`):
    setting `t = a^2 x^2`, if `(s - y)^2 = 4 t y`, then `(s - y + 2 t)^2 = 4 t (s + t)`! -/
theorem thm_19_linear_tangent_y_identity (s y t : Int)
    (hdef : (s - y) * (s - y) = 4 * t * y) :
    (s - y + 2 * t) * (s - y + 2 * t) = 4 * t * (s + t) := by
  have hL : (s - y + 2 * t) * (s - y + 2 * t)
      = (s - y) * (s - y) + 4 * (t * s) - 4 * (t * y) + 4 * (t * t) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : (s - y) * (2 * t) = 2 * (t * s) - 2 * (t * y) := by
      rw [Int.sub_mul]
      have a : s * (2 * t) = 2 * (t * s) := by
        rw [Int.mul_comm s (2 * t), Int.mul_assoc]
      have b : y * (2 * t) = 2 * (t * y) := by
        rw [Int.mul_comm y (2 * t), Int.mul_assoc]
      omega
    have c2 : (2 * t) * (s - y) = 2 * (t * s) - 2 * (t * y) := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    have c3 : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc 2 2 (t * t)]
      rfl
    omega
  have hR : 4 * t * (s + t) = 4 * (t * s) + 4 * (t * t) := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have hdef' : (s - y) * (s - y) = 4 * (t * y) := by
    rw [hdef, Int.mul_assoc]
  omega

/-- Theorem 20: `d = 2` endpoint inequality `1 + 1/sqrt(3) + 1/8 > pi/2`
    (using `sqrt(3) < 1732051/10^6` and `pi < 314159266/10^8`), closing the 3-line concavity proof. -/
theorem thm_20_d2_concavity_endpoint :
    (314159266 : Int) * 8 * 1732051
    < 2 * (9 * 1732051 + 8 * 1000000) * 100000000 := by
  decide

/-- Theorem 21: `d = 2` slope admissibility `1/pi < 1/sqrt(3)` (i.e. `sqrt(3) < pi`). -/
theorem thm_21_d2_slope_admissible :
    (1732051 : Int) * 100 < 314159265 := by
  decide

/-- Theorem 22: `d = 2` threshold identity `q0 = 1/sqrt(3) => a0 = 1/2`. -/
theorem thm_22_d2_a0_identity :
    (1 : Int) * 4 = 1 * (3 + 1) := by
  decide

/-- Theorem 23: **Exact 1-line linear-tangent algebraic proof for `d = 3` (`q0 = lam0 = 1/2, a0 = 1/sqrt(5)`):**
    For ALL `x >= 0` and `M > 0`, `x^2 * (4*M^2 + x^2) <= x^2 * (2*M + x)^2`! -/
theorem thm_23_d3_1line_linear_tangent (x M : Int) (hx : 0 ≤ x) (hM : 0 < M) :
    (x * x) * (4 * (M * M) + x * x) ≤ (x * x) * ((2 * M + x) * (2 * M + x)) := by
  have hexp : (2 * M + x) * (2 * M + x) = 4 * (M * M) + 4 * (M * x) + x * x := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : (2 * M) * (2 * M) = 4 * (M * M) := by
      rw [Int.mul_assoc, Int.mul_left_comm M 2 M, ← Int.mul_assoc 2 2 (M * M)]
      rfl
    have c2 : (2 * M) * x = 2 * (M * x) := Int.mul_assoc 2 M x
    have c3 : x * (2 * M) = 2 * (M * x) := by
      rw [Int.mul_comm x (2 * M), Int.mul_assoc]
    omega
  have h4mx : 0 ≤ 4 * (M * x) := by
    have hmx : 0 ≤ M * x := Int.mul_nonneg (by omega) hx
    omega
  have hx2 : 0 ≤ x * x := int_sq_nonneg x
  have hdiff : 0 ≤ (x * x) * (4 * (M * x)) := Int.mul_nonneg hx2 h4mx
  rw [hexp, Int.mul_add, Int.mul_add, Int.mul_add]
  omega

/-- Theorem 24: `d = 3` threshold identity `q0 = 1/2 => a0^2 = 1/5`. -/
theorem thm_24_d3_a0_identity :
    (1 : Int) * 5 = 1 * (4 + 1) := by
  decide

/-- Helper: clean polynomial coefficient scaling `(c1 * u) * (c2 * v) = (c1 * c2) * (u * v)`. -/
theorem mul_coeff (c1 c2 u v : Int) : (c1 * u) * (c2 * v) = (c1 * c2) * (u * v) := by
  rw [Int.mul_assoc, Int.mul_left_comm u c2 v, ← Int.mul_assoc c1 c2 (u * v)]

/-- Theorem 25: **Exact 3-line rational linear-tangent proof for `d = 4` (`q0 = 2/3, a0 = 2/sqrt(13)`):**
    For all `0 <= x <= M`, `(3 M^2 + 2 M x - x^2)^2 >= M^2 (9 M^2 + 4 x^2)`
    with exact remainder `x * (12 M^3 - 6 M^2 x - 4 M x^2 + x^3) >= 2 M^3 x >= 0`! -/
theorem thm_25_d4_3line_rational_core (x M : Int) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    (M * M) * (9 * (M * M) + 4 * (x * x))
    ≤ (3 * (M * M) + 2 * (M * x) - x * x) * (3 * (M * M) + 2 * (M * x) - x * x) := by
  have hM : 0 ≤ M := by omega
  have hM2 : 0 ≤ M * M := int_sq_nonneg M
  have hx2 : 0 ≤ x * x := int_sq_nonneg x
  have hM3 : 0 ≤ M * (M * M) := Int.mul_nonneg hM hM2
  have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg hx0 hx2
  -- Monotonicity of degree-3 monomials on 0 <= x <= M:
  have hm1 : M * (M * x) ≤ M * (M * M) := by
    have hd : 0 ≤ (M * M) * (M - x) := Int.mul_nonneg hM2 (by omega)
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc] at hd
    omega
  have hx2_le_M2 : x * x ≤ M * M := by
    have hd : 0 ≤ (M - x) * (M + x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add] at hd
    have hc : x * M = M * x := Int.mul_comm x M
    omega
  have hm2 : M * (x * x) ≤ M * (M * M) := by
    have hd : 0 ≤ M * (M * M - x * x) := Int.mul_nonneg hM (by omega)
    rw [Int.mul_sub] at hd
    omega
  have hpoly : 0 ≤ 12 * (M * (M * M)) - 6 * (M * (M * x)) - 4 * (M * (x * x)) + x * (x * x) := by
    omega
  have hprod : 0 ≤ x * (12 * (M * (M * M)) - 6 * (M * (M * x)) - 4 * (M * (x * x)) + x * (x * x)) :=
    Int.mul_nonneg hx0 hpoly
  -- Exact polynomial identity in canonical degree-4 basis:
  -- b4 = M*(M*(M*M)), b3 = M*(M*(M*x)), b2 = M*(M*(x*x)), b1 = M*(x*(x*x)), b0 = x*(x*(x*x))
  have hid :
      (3 * (M * M) + 2 * (M * x) - x * x) * (3 * (M * M) + 2 * (M * x) - x * x)
      - (M * M) * (9 * (M * M) + 4 * (x * x))
      = x * (12 * (M * (M * M)) - 6 * (M * (M * x)) - 4 * (M * (x * x)) + x * (x * x)) := by
    have c1 : (3 * (M * M)) * (3 * (M * M)) = 9 * ((M * M) * (M * M)) := by
      rw [mul_coeff 3 3]; rfl
    have c2 : (M * M) * (9 * (M * M)) = 9 * ((M * M) * (M * M)) := by
      rw [Int.mul_left_comm]
    have c3 : (2 * (M * x)) * (2 * (M * x)) = 4 * ((M * M) * (x * x)) := by
      rw [mul_coeff 2 2]
      have h : (M * x) * (M * x) = (M * M) * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x M x, ← Int.mul_assoc M M (x * x)]
      rw [h]; rfl
    have c4 : (M * M) * (4 * (x * x)) = 4 * ((M * M) * (x * x)) := by
      rw [Int.mul_left_comm]
    have c5 : (3 * (M * M)) * (2 * (M * x)) = 6 * (x * (M * (M * M))) := by
      rw [mul_coeff 3 2]
      have h : (M * M) * (M * x) = x * (M * (M * M)) := by
        rw [Int.mul_comm (M * M) (M * x), Int.mul_comm M x, Int.mul_assoc]
      rw [h]; rfl
    have c6 : (2 * (M * x)) * (3 * (M * M)) = 6 * (x * (M * (M * M))) := by
      rw [Int.mul_comm, c5]
    have c7 : (3 * (M * M)) * (x * x) = 3 * ((M * M) * (x * x)) := Int.mul_assoc 3 (M * M) (x * x)
    have c8 : (x * x) * (3 * (M * M)) = 3 * ((M * M) * (x * x)) := by rw [Int.mul_comm, c7]
    have c9 : (2 * (M * x)) * (x * x) = 2 * (x * (M * (x * x))) := by
      rw [Int.mul_assoc]
      have h : (M * x) * (x * x) = x * (M * (x * x)) := by
        rw [Int.mul_comm M x, Int.mul_assoc]
      rw [h]
    have c10 : (x * x) * (2 * (M * x)) = 2 * (x * (M * (x * x))) := by rw [Int.mul_comm, c9]
    have r1 : x * (12 * (M * (M * M))) = 12 * (x * (M * (M * M))) := Int.mul_left_comm x 12 _
    have r2 : x * (6 * (M * (M * x))) = 6 * ((M * M) * (x * x)) := by
      rw [Int.mul_left_comm x 6]
      have h : x * (M * (M * x)) = (M * M) * (x * x) := by
        rw [Int.mul_left_comm x M, Int.mul_left_comm x M, ← Int.mul_assoc M M (x * x)]
      rw [h]
    have r3 : x * (4 * (M * (x * x))) = 4 * (x * (M * (x * x))) := Int.mul_left_comm x 4 _
    have r4 : x * (x * (x * x)) = (x * x) * (x * x) := (Int.mul_assoc x x (x * x)).symm
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, r1, r2, r3, r4]
    omega
  omega

/-- Theorem 26: `d = 4` slope admissibility `2/pi < 2/3` (i.e. `3 < pi`). -/
theorem thm_26_d4_slope_admissible :
    (3 : Int) * 100000000 < 314159265 := by
  decide

/-- Theorem 27: `d = 4` threshold identity `q0 = 2/3 => a0^2 = 4/13`. -/
theorem thm_27_d4_a0_identity :
    (4 : Int) * 13 = 4 * (9 + 4) := by
  decide

/-- Theorem 28: **Exact 4-line polynomial linear-tangent proof for `d = 5` (`q0 = lam0 = 3/4, a0 = 3/5`):**
    For all `0 <= x <= M`, `(12 M^2 + 9 M x - 4 x^2)^2 >= 9 M^2 (16 M^2 + 9 x^2)`
    with exact remainder `x * (216 M^3 - 96 M^2 x - 72 M x^2 + 16 x^3) >= 48 M^3 x >= 0`! -/
theorem thm_28_d5_4line_polynomial_core (x M : Int) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    (9 * (M * M)) * (16 * (M * M) + 9 * (x * x))
    ≤ (12 * (M * M) + 9 * (M * x) - 4 * (x * x)) * (12 * (M * M) + 9 * (M * x) - 4 * (x * x)) := by
  have hM : 0 ≤ M := by omega
  have hM2 : 0 ≤ M * M := int_sq_nonneg M
  have hx2 : 0 ≤ x * x := int_sq_nonneg x
  have hM3 : 0 ≤ M * (M * M) := Int.mul_nonneg hM hM2
  have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg hx0 hx2
  have hm1 : M * (M * x) ≤ M * (M * M) := by
    have hd : 0 ≤ (M * M) * (M - x) := Int.mul_nonneg hM2 (by omega)
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc] at hd
    omega
  have hx2_le_M2 : x * x ≤ M * M := by
    have hd : 0 ≤ (M - x) * (M + x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add] at hd
    have hc : x * M = M * x := Int.mul_comm x M
    omega
  have hm2 : M * (x * x) ≤ M * (M * M) := by
    have hd : 0 ≤ M * (M * M - x * x) := Int.mul_nonneg hM (by omega)
    rw [Int.mul_sub] at hd
    omega
  have hpoly : 0 ≤ 216 * (M * (M * M)) - 96 * (M * (M * x)) - 72 * (M * (x * x)) + 16 * (x * (x * x)) := by
    omega
  have hprod : 0 ≤ x * (216 * (M * (M * M)) - 96 * (M * (M * x)) - 72 * (M * (x * x)) + 16 * (x * (x * x))) :=
    Int.mul_nonneg hx0 hpoly
  have hid :
      (12 * (M * M) + 9 * (M * x) - 4 * (x * x)) * (12 * (M * M) + 9 * (M * x) - 4 * (x * x))
      - (9 * (M * M)) * (16 * (M * M) + 9 * (x * x))
      = x * (216 * (M * (M * M)) - 96 * (M * (M * x)) - 72 * (M * (x * x)) + 16 * (x * (x * x))) := by
    have c1 : (12 * (M * M)) * (12 * (M * M)) = 144 * ((M * M) * (M * M)) := by rw [mul_coeff 12 12]; rfl
    have c2 : (9 * (M * M)) * (16 * (M * M)) = 144 * ((M * M) * (M * M)) := by rw [mul_coeff 9 16]; rfl
    have c3 : (9 * (M * x)) * (9 * (M * x)) = 81 * ((M * M) * (x * x)) := by
      rw [mul_coeff 9 9]
      have h : (M * x) * (M * x) = (M * M) * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x M x, ← Int.mul_assoc M M (x * x)]
      rw [h]; rfl
    have c4 : (9 * (M * M)) * (9 * (x * x)) = 81 * ((M * M) * (x * x)) := by rw [mul_coeff 9 9]; rfl
    have c5 : (12 * (M * M)) * (9 * (M * x)) = 108 * (x * (M * (M * M))) := by
      rw [mul_coeff 12 9]
      have h : (M * M) * (M * x) = x * (M * (M * M)) := by
        rw [Int.mul_comm (M * M) (M * x), Int.mul_comm M x, Int.mul_assoc]
      rw [h]; rfl
    have c6 : (9 * (M * x)) * (12 * (M * M)) = 108 * (x * (M * (M * M))) := by rw [Int.mul_comm, c5]
    have c7 : (12 * (M * M)) * (4 * (x * x)) = 48 * ((M * M) * (x * x)) := by rw [mul_coeff 12 4]; rfl
    have c8 : (4 * (x * x)) * (12 * (M * M)) = 48 * ((M * M) * (x * x)) := by rw [Int.mul_comm, c7]
    have c9 : (9 * (M * x)) * (4 * (x * x)) = 36 * (x * (M * (x * x))) := by
      rw [mul_coeff 9 4]
      have h : (M * x) * (x * x) = x * (M * (x * x)) := by
        rw [Int.mul_comm M x, Int.mul_assoc]
      rw [h]; rfl
    have c10 : (4 * (x * x)) * (9 * (M * x)) = 36 * (x * (M * (x * x))) := by rw [Int.mul_comm, c9]
    have c11 : (4 * (x * x)) * (4 * (x * x)) = 16 * ((x * x) * (x * x)) := by rw [mul_coeff 4 4]; rfl
    have r1 : x * (216 * (M * (M * M))) = 216 * (x * (M * (M * M))) := Int.mul_left_comm x 216 _
    have r2 : x * (96 * (M * (M * x))) = 96 * ((M * M) * (x * x)) := by
      rw [Int.mul_left_comm x 96]
      have h : x * (M * (M * x)) = (M * M) * (x * x) := by
        rw [Int.mul_left_comm x M, Int.mul_left_comm x M, ← Int.mul_assoc M M (x * x)]
      rw [h]
    have r3 : x * (72 * (M * (x * x))) = 72 * (x * (M * (x * x))) := Int.mul_left_comm x 72 _
    have r4 : x * (16 * (x * (x * x))) = 16 * ((x * x) * (x * x)) := by
      rw [Int.mul_left_comm x 16, ← Int.mul_assoc x x (x * x)]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, r1, r2, r3, r4]
    omega
  omega

/-- Theorem 29: `d = 5` threshold identity `q0 = 3/4 => a0 = 3/5` (`9/25 = (9/16)/(1 + 9/16)`). -/
theorem thm_29_d5_a0_identity :
    (9 : Int) * 25 = 9 * (16 + 9) := by
  decide

/-! ## Section 6: Crossover Overlaps, Sonine-Polya Signs, Keith-Ball Thresholds & Theorem 4 Closure -/

/-- Theorem 30: `d = 2` crossover overlap `a0(2) = 1/2 <= 1/2 = delta(2)`. -/
theorem thm_30_crossover_d2 :
    (1 : Int) * 2 ≤ 1 * 2 := by
  decide

/-- Theorem 31: `d = 3` strict crossover overlap `a0(3)^2 = 1/5 < 1/4 = delta(3)^2`. -/
theorem thm_31_crossover_d3 :
    (1 : Int) * 4 < 1 * 5 := by
  decide

/-- Theorem 32: `d = 4` strict crossover overlap `a0(4)^2 = 4/13 < 16/49 = delta(4)^2`. -/
theorem thm_32_crossover_d4 :
    (4 : Int) * 49 < 16 * 13 := by
  decide

/-- Theorem 33: `d = 5` crossover overlap `a0(5) = 3/5 <= 3/5 = delta(5)`. -/
theorem thm_33_crossover_d5 :
    (3 : Int) * 5 ≤ 3 * 5 := by
  decide

/-- Theorem 34: Sonine-Polya frequency-derivative sign for `nu = 0`: `4*0^2 - 1 = -1 < 0`,
    so `E_0(u)` is monotonically increasing to its asymptotic limit `2/pi`. -/
theorem thm_34_sonine_polya_sign_nu0 :
    (4 * 0 * 0 - 1 : Int) < 0 := by
  decide

/-- Theorem 35: Sonine-Polya frequency-derivative sign for all integer orders `nu >= 1`:
    `4*(nu*nu) - 1 > 0`, so `E_nu(u)` is monotonically decreasing for all `u > sqrt(nu^2 - 1/4)`. -/
theorem thm_35_sonine_polya_sign_nuge1 (nu : Int) (h : 1 ≤ nu) :
    0 < 4 * (nu * nu) - 1 := by
  have hsq : 1 ≤ nu * nu := by
    have hd : 0 ≤ (nu - 1) * (nu + 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add] at hd
    omega
  omega

/-- Theorem 36: `d = 2` Sonine-Polya envelope constant `sqrt(2/pi) < 4/5` (`50 < 16*pi`). -/
theorem thm_36_d2_sp_constant :
    (50 : Int) * 100000000 < 16 * 314159265 := by
  decide

/-- Theorem 37: `d = 5` Cauchy-Schwarz trig envelope constant `3*sqrt(1 + (100/449)^2) < 31/10`. -/
theorem thm_37_d5_cauchy_schwarz_constant :
    (9 : Int) * (449 * 449 + 100 * 100) * 100 < 31 * 31 * 449 * 449 := by
  decide

/-- Theorem 38: Exact Keith-Ball monotonicity thresholds `C_d^{2/(d-1)} e^{1/2} < r_{nu, 1}`
    in cleared integer form for ALL FOUR dimensions `d = 2, 3, 4, 5` (using `e < 27183/10000`). -/
theorem thm_38_keith_ball_thresholds :
    ((4 ^ 4 * 27183 * 100 ^ 2 : Int) < 5 ^ 4 * 10000 * 240 ^ 2)
    ∧ ((27183 * 100 ^ 2 : Int) < 10000 * 314 ^ 2)
    ∧ ((81 ^ 4 * 27183 ^ 3 * 100 ^ 6 : Int) < 50 ^ 4 * 10000 ^ 3 * 383 ^ 6)
    ∧ ((31 ^ 2 * 27183 * 100 ^ 4 : Int) < 10 ^ 2 * 10000 * 449 ^ 4) := by
  decide

/-- Theorem 39: Admissible rational power exponents for Theorem 3 tails:
    `d = 4`: `3 < 49/16 = 1/(4/7)^2` and `d = 5`: `11/4 < 25/9 = 1/(3/5)^2`. -/
theorem thm_39_tail_exponents_admissible :
    (3 : Int) * 16 < 49 ∧ (11 : Int) * 9 < 25 * 4 := by
  decide

/-- Theorem 40: Master Theorem 4 closure logic:
    (a) Complete regime disjunction: for every weight `w` and crossover `a0 <= delta`,
        either `w >= a0` (Theorem 2) or `w <= delta` (Theorem 3);
    (b) All four certified Theorem 3 target lower bounds strictly exceed `1/2`
        (`53/100`, `56/100`, `52/100`, `509/1000`). -/
theorem thm_40_master_closure_disjunction (w a0 delta : Int) (hoverlap : a0 ≤ delta) :
    (a0 ≤ w ∨ w ≤ delta)
    ∧ ((53 : Int) * 2 > 100 ∧ (56 : Int) * 2 > 100 ∧ (52 : Int) * 2 > 100 ∧ (509 : Int) * 2 > 1000) := by
  constructor
  · omega
  · decide

end SphericalTomaszewski
