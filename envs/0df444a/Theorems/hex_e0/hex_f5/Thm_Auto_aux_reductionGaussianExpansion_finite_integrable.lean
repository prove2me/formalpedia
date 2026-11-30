-- Prove2me | Theorems.hex_e0.hex_f5.Thm_Auto_aux_reductionGaussianExpansion_finite_integrable
-- name    : Auto.aux_reductionGaussianExpansion_finite_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:19.706909+00:00
-- url     : https://prove2.me/theorems/e0f50ba4-29df-5917-ad67-a2d9741dc27d
-- title:
--   Auto: aux reduction Gaussian Expansion finite integrable
-- statement:
--   Integrability of the pointwise Gaussian expansion for a finite,
--   label-preserving family.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5476-L5544
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5476-L5544

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionGaussianExpansion_finite_integrable
    {α : Type*} (B : Finset α) (p : α → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : α → Fin 2) (j : ℤ) :
    Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
      ∑ b ∈ B, twoDimensionalGaussian
          (fun r => gaussianExpansionPair (p b) m r j) (u b) v) := by sorry
