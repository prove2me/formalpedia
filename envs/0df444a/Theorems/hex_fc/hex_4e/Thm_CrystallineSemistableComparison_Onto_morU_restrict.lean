-- Prove2me | Theorems.hex_fc.hex_4e.Thm_CrystallineSemistableComparison_Onto_morU_restrict
-- name    : CrystallineSemistableComparison.Onto.morU_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:06.827157+00:00
-- url     : https://prove2.me/theorems/fc4e1b9e-e616-5914-9180-1044f3bf0a91
-- title:
--   Onto: mor U restrict
-- statement:
--   The Onto construction uses the mor U restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L36-L38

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

theorem CrystallineSemistableComparison.Onto.morU_restrict {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (m : CH.Mor F F' (RingHom.id R))
    {U : ObjectProperty C} {U' : ObjectProperty C'} (hU : ∀ T, U' T → U (m.G.obj T)) (n : ℕ) (z : CH.Cn F n) :
    (morU m hU).pullC n ((CH.Mor.restrict F U.ι).pullC n z) = (CH.Mor.restrict F' U'.ι).pullC n (m.pullC n z) := by sorry
