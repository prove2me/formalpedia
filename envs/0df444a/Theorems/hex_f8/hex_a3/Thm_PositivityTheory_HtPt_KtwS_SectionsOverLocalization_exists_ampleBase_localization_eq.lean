-- Prove2me | Theorems.hex_f8.hex_a3.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_exists_ampleBase_localization_eq
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.exists_ampleBase_localization_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:42.730674+00:00
-- url     : https://prove2.me/theorems/f8a3fdfc-8e0c-5872-95d0-6e4a59a213d1
-- title:
--   Sections Over Localization: exists ample Base localization eq
-- statement:
--   The Sections Over Localization construction uses the exists ample Base localization eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L249-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L249-L322

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.exists_ampleBase_localization_eq (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) {i : Fin (N + 1)} (hi : x i ≠ 0) (A : Subalgebra S Ω)
    (hA : A = Kleiman.chartRing S x (Kleiman.singleChart hi)) (p : Ideal A) [hp : p.IsPrime] :
    ∃ l, h l ≠ 0 ∧ ∃ q : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l)), q.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn _ q = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry
