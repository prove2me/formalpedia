-- Prove2me | solution 1 for Catalog.MachineLearning.NoiseFloor.effDim_le_card
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T02:39:12.343914+00:00
-- url     : https://prove2.me/submissions/e9e4ceca-25fd-45db-8243-0e6b413863e9

-- Sol generated from MachineLearning/NoiseFloor/EffectiveDimension.lean
import Mathlib
import Definitions.hex_4b.hex_a2.Def_MachineLearning_NoiseFloor_EffectiveDimension
import Theorems.hex_f0.hex_e1.Thm_Catalog_MachineLearning_NoiseFloor_mode_mem_Ico
/-
# The Noise-Floor Principle, Part I: Effective Dimension

Round-6 hypothesis closure, Phase A.  This file develops the *spectral effective
dimension*

  `effDim a b = ∑ i, a i / (a i + b)`

of a nonnegative "signal spectrum" `a : ι → ℝ` measured at a "noise level" `b > 0`.
It is the scalar shadow of the matrix quantity `tr (A (A + b•1)⁻¹)` (the
*trace lemma frontier*, formalised in `TraceLemma.lean`), and it is the exact
value of the information-theoretic noise floor of any linear spectral filter
(formalised in `NoiseFloorPrinciple.lean`).

Main results:

* `effDim_nonneg`, `effDim_le_card`, `effDim_le_min`
* `effDim_le_trace_div`      — the *trace bound* `d_eff ≤ tr(a)/b`
* `effDim_antitone_level`    — monotone decreasing in the noise level
* `effDim_mono_spectrum`     — monotone increasing in the spectrum
* `effDim_doubling`          — `d_eff(b/2) ≤ 2 d_eff(b)`: the noise floor has no
                               sharp cliff (a Muckenhoupt-style doubling property)
* `effDim_scale_invariant`   — joint scaling invariance `d_eff(ca, cb) = d_eff(a,b)`
* `effDim_concave`           — concavity in the spectrum (mixing signals cannot help)
* `count_le_two_mul_effDim`  — `#{i : b ≤ a i} ≤ 2 d_eff`: every *resolvable* mode
                               contributes at least one half to the effective dimension.
-/

open Catalog.MachineLearning.NoiseFloor

open Finset

variable {ι : Type*} [Fintype ι]



variable {a : ι → ℝ} {b : ℝ}














variable {a : ι → ℝ} {b : ℝ}





open Catalog.MachineLearning.NoiseFloor in
theorem solution(ha : ∀ i, 0 ≤ a i) (hb : 0 < b) :
    effDim a b ≤ (Fintype.card ι : ℝ) := by
  classical
  have : effDim a b ≤ ∑ _i : ι, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => (mode_mem_Ico ha hb i).2.le
  simpa [Finset.card_univ] using this
