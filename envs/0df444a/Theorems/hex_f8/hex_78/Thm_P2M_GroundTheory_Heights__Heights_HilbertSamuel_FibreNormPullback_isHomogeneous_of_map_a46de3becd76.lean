-- Prove2me | Theorems.hex_f8.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_isHomogeneous_of_map_a46de3becd76
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_isHomogeneous_of_map_a46de3becd76
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:51.983989+00:00
-- url     : https://prove2.me/theorems/f8787bd5-b201-50a5-a1e3-511aaa02d6ea
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback is Homogeneous of map a46de3becd76: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback is Homogeneous of map
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback is Homogeneous of map a46de3becd76 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback is Homogeneous of map a46de3becd76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L25-L27

import Mathlib
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_84.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormRoots
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_95.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPullback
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormPullback

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_isHomogeneous_of_map_a46de3becd76 {σ : Type} {F : MvPolynomial σ ℤ} {m : ℕ}
    (h : (map (Int.castRingHom ℚ) F).IsHomogeneous m) : F.IsHomogeneous m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormPullback».«isHomogeneous_of_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_isHomogeneous_of_map_a46de3becd76
