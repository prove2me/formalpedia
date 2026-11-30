-- Prove2me | Theorems.hex_eb.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_pow_mem_pairRing_8d159c224831
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_pow_mem_pairRing_8d159c224831
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:51.053279+00:00
-- url     : https://prove2.me/theorems/eb5efe39-99b3-5f5e-9e22-4c1a6ed90e51
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div pow mem pair Ring 8d159c224831: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div pow mem pair Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div pow mem pair Ring 8d159c224831 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div pow mem pair Ring 8d159c224831 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L458-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L458-L491

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_pow_mem_pairRing_8d159c224831 {i' : Fin (N' + 1)} (hi' : x' i' ≠ 0) (i : Fin (N + 1)) (k : ℕ) (y : Ω)
    (hy : y ∈ ((Kleiman.pullSys (S := S) x x').pow k).sub (Kleiman.singleChart hi')) :
    y / x i ^ k ∈ pairRing S x' x i' i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«div_pow_mem_pairRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_pow_mem_pairRing_8d159c224831
