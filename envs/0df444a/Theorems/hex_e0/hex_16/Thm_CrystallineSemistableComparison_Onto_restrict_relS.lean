-- Prove2me | Theorems.hex_e0.hex_16.Thm_CrystallineSemistableComparison_Onto_restrict_relS
-- name    : CrystallineSemistableComparison.Onto.restrict_relS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:07.83568+00:00
-- url     : https://prove2.me/theorems/e0161446-d5e7-56e5-88cb-9eaff8b4bbcf
-- title:
--   Onto: restrict rel S
-- statement:
--   The Onto construction uses the restrict rel S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L43-L44

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf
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
universe u v u' v'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

theorem CrystallineSemistableComparison.Onto.restrict_relS (F : C ⥤ ModuleCat.{0} R) (U Q : ObjectProperty C) (n : ℕ) (z : CH.Cn F n) (hz : z ∈ relS F Q n) :
    (CH.Mor.restrict F U.ι).pullC n z ∈ relS (U.ι ⋙ F) (fun T => Q T.obj) n := by sorry
