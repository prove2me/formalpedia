-- Prove2me | Theorems.hex_e4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_between_eed39202e4e4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_between_eed39202e4e4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:07:58.082227+00:00
-- url     : https://prove2.me/theorems/e457397c-61e7-512e-8937-d222b7028709
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring between eed39202e4e4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring between eed392
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring between eed39202e4e4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring between eed39202e4e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L193-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L193-L206

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_between_eed39202e4e4 {i : Fin (N + 1)} (hi : x i ≠ 0) (n : ℤ) (s : Fin m → Ω) (w : Fin m → Ω)
    (hw : ∀ a b, x i ^ (-n) * s a * w b ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i))
    {j : Fin m} (hj : s j ≠ 0) (b : Fin m) :
    chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i) ≤ graphRing S x s i j ∧
      graphRing S x s i j ≤ powMulMem _ _ (hw j b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«graphRing_between» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_between_eed39202e4e4
