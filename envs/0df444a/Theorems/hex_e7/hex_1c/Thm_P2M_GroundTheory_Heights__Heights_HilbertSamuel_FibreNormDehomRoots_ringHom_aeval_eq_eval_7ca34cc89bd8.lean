-- Prove2me | Theorems.hex_e7.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_eq_eval_7ca34cc89bd8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_eq_eval_7ca34cc89bd8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:22.89416+00:00
-- url     : https://prove2.me/theorems/e71cbfe3-f00c-5672-9861-80e8a49c708e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval eq eval 7ca34cc89bd8: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval eq eval 7ca34cc89bd8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval eq eval 7ca34cc89bd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L89-L94

import Mathlib
import Definitions.hex_95.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_eq_eval_7ca34cc89bd8 {A A' σ : Type*} [CommRing A] [CommRing A'] [Algebra ℤ A] (φ : A →+* A')
    (x : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval x f) = eval (fun p => φ (x p)) (map (Int.castRingHom A') f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormDehomRoots».«ringHom_aeval_eq_eval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_eq_eval_7ca34cc89bd8
