-- Prove2me | Theorems.hex_ea.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecCochReduce_map_map_int_98b3a3667647
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecCochReduce_map_map_int_98b3a3667647
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:38.507599+00:00
-- url     : https://prove2.me/theorems/ea842634-c1c3-5500-9f6b-cac0c9972d9f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Coch Reduce map map int 98b3a3667647: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Coch Reduce map map int 98b3a3667647
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Coch Reduce map map int 98b3a3667647 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Coch Reduce map map int 98b3a3667647 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecCochReduce.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecCochReduce.lean#L11-L15

import Mathlib
import Definitions.hex_c8.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecCochReduce
import Definitions.hex_de.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecCochReduce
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecCochReduce_map_map_int_98b3a3667647 {K : Type} {ι : K → Type} (p : ℕ) (f : MRing ι) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.map (Int.castRingHom ℤ) f) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecCochReduce».«map_map_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecCochReduce_map_map_int_98b3a3667647
