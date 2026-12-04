-- Prove2me | Theorems.hex_e7.hex_fc.Thm_CrystallineSemistableComparison_Onto_f_chart2
-- name    : CrystallineSemistableComparison.Onto.f_chart2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:21:02.608834+00:00
-- url     : https://prove2.me/theorems/e7fc928c-ceae-5e93-a329-ba418af6119f
-- title:
--   Onto: f chart2
-- statement:
--   The Onto construction uses the f chart2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L138-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L138-L146

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}

theorem CrystallineSemistableComparison.Onto.f_chart2 (B : Blow q i π D d) (α : B.ι) (k : Fin d) (V : Y.Opens) (h : V ≤ (B.c α).C k) :
    V.topIso.hom.hom (B.f (Y.homOfLE h ≫ B.σ α k)) =
      (π.appLE (B.V α) V (h.trans ((B.c α).C_le k))).hom ((B.c α).t k) := by sorry
