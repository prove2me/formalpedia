-- Prove2me | Theorems.hex_f8.hex_51.Thm_CrystallineSemistableComparison_Onto_capU_eq
-- name    : CrystallineSemistableComparison.Onto.capU_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:01:24.962915+00:00
-- url     : https://prove2.me/theorems/f8514f9c-4836-564e-aeb8-4b746739eaff
-- title:
--   Onto: cap U eq
-- statement:
--   The Onto construction uses the cap U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L42-L52

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.capU_eq (hSL : SiteLaws) {K : Type} [CommRing K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
    {ι : Type} [DecidableEq ι] (f : ι → Z.Opens) (S : Finset ι) (hS : S.Nonempty) :
    capU (fun o => inU q (f o)) S = inU q (S.inf f) := by sorry
