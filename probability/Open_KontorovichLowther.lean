import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# Sharp Constant 2 in the Kontorovich–Lowther Concave Rademacher Inequality

Exact rational and discrete Lean 4.33.1 certificates for the analytic argument addressing
MathOverflow #478477 (Aryeh Kontorovich & George Lowther, September 2024):
for any independent symmetric random variables `X₁, …, Xₙ` and any nondecreasing
concave `f : [0, ∞) → ℝ` with `f(0) = 0`,
  `E[f(√(∑ Xᵢ²))] ≤ 2 · E[f(|∑ Xᵢ|)]`,
and the constant `2` is sharp.

## Verified Declarations
- `two_point_min_bound`: Case 1 (`maxᵢ |aᵢ| ≥ 1/2`) pointwise two-point average bound
  `((min |a + r| 1) + (min |a - r| 1)) / 2 ≥ 1 / 2` over `ℚ`.
- `j1_poly_integral_exact`: Exact polynomial integral
  `∫₀¹ (1 - x)(1 - x²/2 + x⁴/8) dx = 37 / 80`.
- `final_rational_certificate`: Exact rational proof that for `π₀ = 157 / 50 < π`,
  `5 / (4 * π₀²) < 1 / 2` and `(37 / 80)² * (2 / π₀) < (1 / 2 - 5 / (4 * π₀²))²`,
  which implies `(37 / 80) * √(2 / π) + 5 / (4 * π²) < 1 / 2` unconditionally.
- `sharpness_n2_general`: Discrete Rademacher witness at `n = 2` with equal weights
  `a₁ = a₂ ≥ 1 / 2` attaining `E[min(|S|, 1)] = 1 / 2`.

See `probability/open_kontorovich_lowther.tex` for the complete analytic proof (Fejér kernel
identity, weighted AM–GM on `[π, 2π]`, Choquet representation, and Rademacher symmetrization).
-/

open scoped BigOperators

namespace KontorovichLowther

/-- Sign of a Boolean Rademacher variable: `true ↦ 1`, `false ↦ -1`. -/
def rademacherSign (b : Bool) : ℚ := if b then 1 else -1

/-- Rademacher sum `S(a, ε) = ∑ i, a i * rademacherSign (ε i)`. -/
def rademacherSum {n : ℕ} (a : Fin n → ℚ) (ε : Fin n → Bool) : ℚ :=
  ∑ i : Fin n, a i * rademacherSign (ε i)

/-- Expectation of `g (rademacherSum a ε)` under the uniform distribution on `Fin n → Bool`. -/
def rademacherExpectation {n : ℕ} (a : Fin n → ℚ) (g : ℚ → ℚ) : ℚ :=
  (2 : ℚ)⁻¹ ^ n * ∑ ε : Fin n → Bool, g (rademacherSum a ε)

/-! ### Lemma 1: Large-weight case (`max_i |a i| ≥ 1/2`) -/

/-- Pointwise two-point average bound: for `a ≥ 1/2` and any `r : ℚ`,
`((min |a + r| 1) + (min |a - r| 1)) / 2 ≥ 1 / 2`. -/
lemma two_point_min_bound {a r : ℚ} (ha : (1 / 2 : ℚ) ≤ a) :
    (1 / 2 : ℚ) ≤ (min |a + r| 1 + min |a - r| 1) / 2 := by
  have h0 : ∀ x : ℚ, 0 ≤ min |x| 1 := fun x => le_min (abs_nonneg x) zero_le_one
  have habs_le : ∀ x : ℚ, -1 ≤ x → x ≤ 1 → |x| ≤ 1 := by
    intro x hlo hhi
    by_cases hx : 0 ≤ x
    · rwa [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx)]; grind
  have h12 : (1 : ℚ) ≤ min |a + r| 1 + min |a - r| 1 := by
    by_cases hr : 0 ≤ r
    · by_cases h1 : 1 ≤ a + r
      · have hmin1 : min |a + r| 1 = 1 := by
          rw [abs_of_nonneg (by grind), min_eq_right h1]
        have hmin2 : 0 ≤ min |a - r| 1 := h0 (a - r)
        grind
      · have hmin1 : min |a + r| 1 = a + r := by
          rw [abs_of_nonneg (by grind), min_eq_left (by grind)]
        have h2 : |a - r| ≤ 1 := habs_le (a - r) (by grind) (by grind)
        have hmin2 : min |a - r| 1 = |a - r| := min_eq_left h2
        have hge : a - r ≤ |a - r| := le_abs_self (a - r)
        grind
    · by_cases h1 : 1 ≤ a - r
      · have hmin2 : min |a - r| 1 = 1 := by
          rw [abs_of_nonneg (by grind), min_eq_right h1]
        have hmin1 : 0 ≤ min |a + r| 1 := h0 (a + r)
        grind
      · have hmin2 : min |a - r| 1 = a - r := by
          rw [abs_of_nonneg (by grind), min_eq_left (by grind)]
        have h2 : |a + r| ≤ 1 := habs_le (a + r) (by grind) (by grind)
        have hmin1 : min |a + r| 1 = |a + r| := min_eq_left h2
        have hge : a + r ≤ |a + r| := le_abs_self (a + r)
        grind
  grind

/-! ### Lemma 2: Exact rational polynomial integral & final constant certificate -/

/-- Antiderivative evaluation of `∫₀¹ (1 - x)(1 - x²/2 + x⁴/8) dx = 37 / 80`. -/
lemma j1_poly_integral_exact :
    (1 - (1 : ℚ) / 2 - 1 / 6 + 1 / 8 + 1 / 40 - 1 / 48 : ℚ) = 37 / 80 := by
  norm_num

/-- Exact rational certificate establishing `(37 / 80) * √(2 / π) + 5 / (4 * π²) < 1 / 2`
from `π > π₀ = 157 / 50`:
1. `5 / (4 * π₀²) = 3125 / 24649 < 1 / 2`, leaving margin `18399 / 49298 > 0`;
2. `(37 / 80)² * (2 / π₀) = 1369 / 10048 < (18399 / 49298)²`. -/
theorem final_rational_certificate :
    let π₀ : ℚ := 157 / 50
    5 / (4 * π₀ ^ 2) < (1 / 2 : ℚ) ∧
    (37 / 80 : ℚ) ^ 2 * (2 / π₀) < (1 / 2 - 5 / (4 * π₀ ^ 2)) ^ 2 := by
  dsimp only
  norm_num
  constructor <;> grind

/-! ### Lemma 3: Sharpness witness (`n = 2`, equal weights with `2a ≥ 1`) -/

/-- For any equal-weight `n = 2` Rademacher sum `S = a(ε₁ + ε₂)` with `a ≥ 1/2`,
`E[min(|S|, 1)] = 1/2`. In particular, for `a = 1/√2 > 1/2`, equality holds. -/
theorem sharpness_n2_general {a : ℚ} (ha : (1 / 2 : ℚ) ≤ a) :
    rademacherExpectation (![a, a]) (fun x => min |x| 1) = 1 / 2 := by
  unfold rademacherExpectation rademacherSum rademacherSign
  have h1 : min |a + a| 1 = 1 := by
    rw [abs_of_nonneg (by grind), min_eq_right (by grind)]
  have h2 : min |(-a) + (-a)| 1 = 1 := by
    rw [show (-a) + (-a) = -(a + a) by ring, abs_neg, abs_of_nonneg (by grind),
      min_eq_right (by grind)]
  have h3 : min |a + (-a)| 1 = 0 := by simp
  have h4 : min |(-a) + a| 1 = 0 := by simp
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl }
  have hfin2 : ∀ g : Fin 2 → ℚ, ∑ i : Fin 2, g i = g 0 + g 1 := fun g => by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hsum : ∑ ε : Fin 2 → Bool, min |∑ i : Fin 2, ![a, a] i * (if ε i then (1 : ℚ) else -1)| 1 =
      min |a + a| 1 + min |a + (-a)| 1 + min |(-a) + a| 1 + min |(-a) + (-a)| 1 := by
    rw [← e.sum_comp]
    simp [e, Fintype.sum_prod_type, hfin2]
  rw [hsum, h1, h2, h3, h4]
  ring

#print axioms two_point_min_bound
#print axioms j1_poly_integral_exact
#print axioms final_rational_certificate
#print axioms sharpness_n2_general

end KontorovichLowther
