-- Prove2me | Theorems.hex_e1.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_segreJoin_le_9af570fabf4e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_segreJoin_le_9af570fabf4e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:02.914131+00:00
-- url     : https://prove2.me/theorems/e1d1738d-bc18-5420-9bbb-6710ce031612
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts segre Join le 9af570fabf4e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts segre Join
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts segre Join le 9af570fabf4e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts segre Join le 9af570fabf4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L182-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L182-L211

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_segreJoin_le_9af570fabf4e [DecidableEq K] :
    modelPts S (segreJoin y) ⊆ modelPts S (oneBlock (segreVec y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«modelPts_segreJoin_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_segreJoin_le_9af570fabf4e
