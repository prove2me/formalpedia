-- Prove2me | Theorems.hex_df.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreBlock_le_cd8ae8a23300
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreBlock_le_cd8ae8a23300
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:25:50.510134+00:00
-- url     : https://prove2.me/theorems/df115118-a6ed-5f77-b066-f3b68e3ff6e8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Block le cd8ae8a23300: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Block le cd8ae8a23300
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Block le cd8ae8a23300 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Block le cd8ae8a23300 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L115-L120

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreBlock_le_cd8ae8a23300 (d c : ∀ k, ι k) :
    chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d) ≤
      chartRingOver S (segreJoin y) (segreChart d c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreBlock_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreBlock_le_cd8ae8a23300
