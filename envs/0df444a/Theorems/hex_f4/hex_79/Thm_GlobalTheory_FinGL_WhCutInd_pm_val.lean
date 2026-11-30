-- Prove2me | Theorems.hex_f4.hex_79.Thm_GlobalTheory_FinGL_WhCutInd_pm_val
-- name    : GlobalTheory.FinGL.WhCutInd.pm_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:56:02.36655+00:00
-- url     : https://prove2.me/theorems/f4794d36-ef78-5286-a854-ac5a0beeb56b
-- title:
--   Wh Cut Ind: pm val
-- statement:
--   The Wh Cut Ind construction uses the pm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerateWhittakerDimParabolicInductionCuspidal.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerateWhittakerDimParabolicInductionCuspidal.lean#L39-L40

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenCoindMackeyDoubleCosetsStatement
import Definitions.hex_f1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfRootInUnipotentRadicalStatement
import Definitions.hex_e6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfBlockCutCuspidalStatement
import Definitions.hex_3a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenSortingPermEqLeviWhittakerStatement
import Definitions.hex_f4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.WhCutInd
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.WhCutInd.pm_val (w : Equiv.Perm (Fin r)) (a c : Fin r) :
    (pm F w : Matrix (Fin r) (Fin r) F) a c = if a = w c then 1 else 0 := by sorry
