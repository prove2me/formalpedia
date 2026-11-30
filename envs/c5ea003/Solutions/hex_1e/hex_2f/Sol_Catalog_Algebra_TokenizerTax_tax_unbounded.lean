-- Prove2me | solution 1 for Catalog.Algebra.TokenizerTax.tax_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T12:04:55.61374+00:00
-- url     : https://prove2.me/submissions/e233b71e-0e51-4c70-b878-75545253cf75

-- Sol generated from Algebra/TokenizerTaxMultiplicative.lean
import Mathlib
import Definitions.hex_98.hex_f6.Def_Algebra_TokenizerTaxMultiplicative
import Theorems.hex_b8.hex_a9.Thm_Catalog_Algebra_TokenizerTax_budget_baseline
import Theorems.hex_00.hex_04.Thm_Catalog_Algebra_TokenizerTax_budget_language
import Theorems.hex_d0.hex_01.Thm_Catalog_Algebra_TokenizerTax_one_lt_amp
/-
# The algebra of the tokenizer tax: why a `+4` key tax becomes `+16` at long context

## The experiment (NET-88, German prose, ctx = 4096, gate exact, 3 held-out windows)

| k        | 24    | 32    | 40    | 48    | 56    |
|----------|-------|-------|-------|-------|-------|
| retained | 0.953 | 0.966 | 0.973 | 0.975 | 0.976 |

Every point fails the `0.98` bar; the additive `+4` fine-step penalty that a language
shift costs at short context has grown to `≥ +16` at `4096`, an exact `4×` amplification
matching the acceleration of the baseline requirement itself.

## The model formalised here

The measured curve is a *power-law recall deficit*

`deficit A a k = A * k ^ (-a)`,   `retained = 1 - deficit`,

a two-parameter family whose log–log fit to the table above is `a ≈ 0.810`, `A ≈ 0.582`
(see `ComputationalEvidence.md`; residuals `< 0.004` on all five points).  The *amplitude*
`A` is where the two experimental knobs enter:

* the **context length** `C`, through `A = A₀ * C ^ b` (longer context ⇒ more mass to
  recover), and
* the **language**, through a *fragmentation ratio* `lam`: German prose spends `lam > 1`
  tokens per unit of English content, so the effective context is `lam * C`.

The exact key budget needed to clear a retention bar `τ` is then
`budget A a τ = (A / (1 - τ)) ^ a⁻¹` (`budget_iff` proves this is *exactly* the
requirement, not a bound).

## What is proved

* `budget_iff` — the budget functional is the exact threshold of the retention gate.
* `budget_smul` — `budget` is homogeneous of degree `a⁻¹` in the amplitude: the language
  and context knobs act on it by *multiplication*.
* `ampHom` — the amplification factor `lam ↦ lam ^ (b / a)` is a monoid homomorphism
  `ℝ≥0 →* ℝ≥0` (the tax is a *character* of the fragmentation group), and
  `amplification_universal` shows it is independent of the bar `τ` and of `A₀`.
* `tax_eq_amp_mul_baseline`, `tax_amplification` — **the multiplicative law**: the
  additive tax is a fixed multiple of the baseline requirement, hence its amplification
  between two contexts *equals* the acceleration of the baseline.  `tax_four_to_sixteen`
  is the NET-88 instance: baseline `×4` forces `+4 ↦ +16`.
* `tax_unbounded`, `tax_not_constant` — P2/P3 refuted: the tax neither dissolves nor
  stays at a fixed additive offset; it diverges.
* `budget_superlinear_of_exponent_lt_one` — the *explosion*: because the measured recall
  exponent satisfies `a < 1`, the budget responds *superlinearly* to the amplitude, so the
  tax factor `lam ^ (b / a)` strictly exceeds the naive token ratio `lam ^ b`.
* `net88_exponent_lt_one` — `a < 1` is *forced* by the two measured anchors
  `deficit 24 = 0.047`, `deficit 56 = 0.024`; it is not an assumption.
* `net88_all_points_fail`, `net88_budget_gt_56` — from the single measured anchor at
  `k = 56` the whole row fails and the true requirement exceeds `56`.
-/

open Catalog.Algebra.TokenizerTax

open Real

/-! ## The power-law recall model -/






/-! ### Elementary positivity and monotonicity -/





/-! ## The budget functional is the exact gate threshold -/


/-! ## Homogeneity: the two knobs act multiplicatively -/




/-! ## The amplification factor is a character of the fragmentation group -/







/-! ## The multiplicative law: amplification of the tax = acceleration of the baseline -/


/-- The tax is a *fixed multiple* of the baseline requirement. -/
theorem tax_eq_amp_mul_baseline {A₀ b a τ lam C : ℝ} (hA : 0 ≤ A₀)
    (hτ : τ < 1) (hlam : 0 ≤ lam) (hC : 0 ≤ C) :
    tax A₀ b a τ lam C = (amp a b lam - 1) * budget (amplitude A₀ b 1 C) a τ := by
  unfold tax
  rw [budget_language hA hτ hlam hC]
  ring




/-! ## P2 and P3 refuted: the tax neither dissolves nor stays put -/



/-! ## The explosion: a sub-linear recall exponent makes the budget super-linear -/



/-! ## The measured anchors -/






open Catalog.Algebra.TokenizerTax in
theorem solution{A₀ b a τ lam : ℝ} (hA : 0 < A₀) (ha : 0 < a) (hb : 0 < b)
    (hτ : τ < 1) (hlam : 1 < lam) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ M < tax A₀ b a τ lam C := by
  have h1τ : (0:ℝ) < 1 - τ := by linarith
  set K : ℝ := (A₀ / (1 - τ)) ^ a⁻¹ with hK
  have hKpos : 0 < K := Real.rpow_pos_of_pos (div_pos hA h1τ) _
  have hamp : 1 < amp a b lam := one_lt_amp ha hb hlam
  set c : ℝ := (amp a b lam - 1) * K with hc
  have hcpos : 0 < c := mul_pos (by linarith) hKpos
  set t : ℝ := |M| + 1 with ht
  have htpos : 0 < t := by positivity
  refine ⟨(t / c) ^ (a / b), Real.rpow_pos_of_pos (div_pos htpos hcpos) _, ?_⟩
  have hCnn : (0:ℝ) ≤ (t / c) ^ (a / b) := (Real.rpow_pos_of_pos (div_pos htpos hcpos) _).le
  rw [tax_eq_amp_mul_baseline hA.le hτ (by linarith) hCnn,
    budget_baseline hA.le hτ hCnn]
  rw [← Real.rpow_mul (div_pos htpos hcpos).le]
  have hexp : a / b * (b / a) = 1 := by field_simp
  rw [hexp, Real.rpow_one]
  have hval : (amp a b lam - 1) * (K * (t / c)) = t := by
    field_simp [hc]
    ring
  calc M ≤ |M| := le_abs_self M
    _ < t := by linarith
    _ = (amp a b lam - 1) * (K * (t / c)) := hval.symm
