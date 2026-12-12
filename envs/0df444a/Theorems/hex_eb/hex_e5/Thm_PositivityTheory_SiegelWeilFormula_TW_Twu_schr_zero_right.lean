-- Prove2me | Theorems.hex_eb.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_TW_Twu_schr_zero_right
-- name    : PositivityTheory.SiegelWeilFormula.TW.Twu.schr_zero_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:20:40.452305+00:00
-- url     : https://prove2.me/theorems/ebe5119c-c480-5ad9-990b-beb58c167585
-- title:
--   Twu: schr zero right
-- statement:
--   The Twu construction uses the schr zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnipotentBorelTuples/TranslationInvariantFunctionalHaar.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnipotentBorelTuples/TranslationInvariantFunctionalHaar.lean#L19-L22

import Definitions.hex_d9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElementStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_90.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_TChart
import Definitions.hex_57.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnipotentBorelTuples_TranslationInvariantFunctionalHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TW PositivityTheory.SiegelWeilFormula.TW.Twu
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.SiegelWeilFormula.TW.Twu.schr_zero_right (ψ : AddChar (AF F) ℂ) {κ : Type} [Fintype κ] (a : κ → AF F) (φ : (κ → AF F) → ℂ) :
    schr ψ (a, 0) φ = fun x => φ (x + a) := by sorry
