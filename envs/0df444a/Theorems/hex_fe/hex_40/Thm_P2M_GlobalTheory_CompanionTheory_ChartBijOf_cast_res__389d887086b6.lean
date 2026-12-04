-- Prove2me | Theorems.hex_fe.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_ChartBijOf_cast_res__389d887086b6
-- name    : P2M_GlobalTheory_CompanionTheory_ChartBijOf_cast_res__389d887086b6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:46:57.99941+00:00
-- url     : https://prove2.me/theorems/fe409921-e658-5c4e-9c3a-c80172c62b85
-- title:
--   P2 M Global Theory Companion Theory Chart Bij Of cast res  389d887086b6: P2 M Global Theory Companion Theory Chart Bij Of cast res  389d887086b6
-- statement:
--   The P2 M Global Theory Companion Theory Chart Bij Of cast res  389d887086b6 construction uses the P2 M Global Theory Companion Theory Chart Bij Of cast res  389d887086b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterEqBasicOpen.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterEqBasicOpen.lean#L157-L161

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)

theorem P2M_GlobalTheory_CompanionTheory_ChartBijOf_cast_res__389d887086b6 {U₀ U₁ U : ObjectProperty C} (e : U₀ = U₁) (h : U₀ ≤ U) (h' : U₁ ≤ U) (n : ℕ)
    (x : (RC F U hQ).H n) :
    castH F hQ e n ((RC.res F hQ h).mapH n x) = (RC.res F hQ h').mapH n x := by sorry

alias «GlobalTheory».«CompanionTheory».«ChartBijOf».«cast_res'» := P2M_GlobalTheory_CompanionTheory_ChartBijOf_cast_res__389d887086b6
