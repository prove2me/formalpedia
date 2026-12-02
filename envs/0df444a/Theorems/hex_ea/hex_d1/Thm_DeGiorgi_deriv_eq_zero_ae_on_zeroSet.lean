-- Prove2me | Theorems.hex_ea.hex_d1.Thm_DeGiorgi_deriv_eq_zero_ae_on_zeroSet
-- name    : DeGiorgi.deriv_eq_zero_ae_on_zeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:56:26.04618+00:00
-- url     : https://prove2.me/theorems/ead1756d-43a2-5f55-8af2-137e24684469
-- title:
--   De Giorgi: deriv eq zero ae on zero Set
-- statement:
--   **1D Stampacchia (a.e.)**: for `f` differentiable a.e., `f' = 0` a.e. on `{f = 0}`.
--
--   Proof: {f=0 ∧ f'≠0 ∧ f differentiable} ⊆ {isolated points of {f=0}}, which is
--   countable (hence measure 0). The remaining set {f not differentiable} has measure 0
--   by hypothesis.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L99-L132
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L99-L132

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.deriv_eq_zero_ae_on_zeroSet {f : ℝ → ℝ}
    (hf_diff : ∀ᵐ x, HasDerivAt f (deriv f x) x) :
    ∀ᵐ x, f x = 0 → deriv f x = 0 := by sorry
