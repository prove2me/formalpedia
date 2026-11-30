-- Prove2me | Theorems.hex_f4.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_liftPoly_fbc32166c0bb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_liftPoly_fbc32166c0bb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:00.806116+00:00
-- url     : https://prove2.me/theorems/f4a41570-5333-5c74-b11c-3c890a6a93eb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map lift Poly fbc32166c0bb: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map lift Poly fbc32166c0bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map lift Poly fbc32166c0bb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction map lift Poly fbc32166c0bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L97-L101

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (p : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_liftPoly_fbc32166c0bb [NeZero p] (F : MRingOver (ZMod p) ι) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (liftPoly p F) = F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«map_liftPoly» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_liftPoly_fbc32166c0bb
