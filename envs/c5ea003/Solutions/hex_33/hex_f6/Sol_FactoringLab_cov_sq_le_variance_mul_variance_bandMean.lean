-- Prove2me | solution 1 for FactoringLab.cov_sq_le_variance_mul_variance_bandMean
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T03:22:47.788166+00:00
-- url     : https://prove2.me/submissions/cebdf5ab-8313-49f2-b11e-545e9b02fc14

-- Sol generated from Probability/StructuralOrthogonality.lean
import Mathlib
import Definitions.hex_17.hex_4b.Def_Probability_StructuralOrthogonality
import Theorems.hex_68.hex_5a.Thm_FactoringLab_cov_eq_cov_bandMean
import Theorems.hex_88.hex_d4.Thm_FactoringLab_cov_sq_le_variance_mul
/-
# Structural Orthogonality (Factoring Lab, Phase A v19c)

The *core* pattern of the eight-barrier framework, stated and proved as a
theorem of elementary probability on a finite sample space.

Setting.  A finite population `Ω` of semiprimes (or of any objects), each
carrying a *band label* `n i` (in the lab: the size band `N / 40`, or simply
`N` itself), and a *target* `Y i` (in the lab: the smaller prime factor `p`).
An *invariant computable from `N` alone* is exactly a random variable of the
form `g ∘ n`.

Main results.

* `FactoringLab.structural_orthogonality`: every invariant `g ∘ n` computable
  from the band label alone is orthogonal to the *residual* `Y - E[Y | n]`.
  This is the exact sense in which "any computable function of `N` alone is
  `N`-only": it carries no information about `Y` beyond the band mean.
* `FactoringLab.cov_eq_cov_bandMean`: consequently the covariance of any such
  invariant with `Y` equals its covariance with the band means, i.e. *all*
  observed correlation is explained by the band.
* `FactoringLab.nearEqualN_test`: the formal near-equal-`N` test.  If the band
  means of `Y` are constant across the population, then **every** invariant
  computable from `n` alone has exactly zero covariance with `Y`.
* `FactoringLab.corr_zero_of_bandMean_const`: the same conclusion for the
  Pearson correlation coefficient.
-/

open FactoringLab

open Finset

variable {ι κ : Type*} [DecidableEq κ]


















/-! ### Quantitative form: no `N`-only invariant predicts better than the band mean -/






/-! ### Quantitative near-equal-`N` test: Cauchy–Schwarz against the band spread -/




/-! ### Free-witness aggregation -/





open FactoringLab in
theorem solution(Ω : Finset ι) (n : ι → κ) (Y : ι → ℝ)
    (g : κ → ℝ) :
    (cov Ω (fun i => g (n i)) Y) ^ 2
      ≤ variance Ω (fun i => g (n i)) * variance Ω (bandMean Ω n Y) := by
  rw [cov_eq_cov_bandMean Ω n Y g]
  exact cov_sq_le_variance_mul Ω _ _
