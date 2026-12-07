-- Prove2me | Theorems.hex_e5.hex_e3.Thm_GlobalTheory_HoweR_fockCoinvariantKernel_highestWeight_admissible
-- name    : GlobalTheory.HoweR.fockCoinvariantKernel_highestWeight_admissible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:06:17.902438+00:00
-- url     : https://prove2.me/theorems/e5e3ed3e-f17d-58c5-9195-46f27d2c7fba
-- title:
--   Howe R: fock Coinvariant Kernel highest Weight admissible
-- statement:
--   The Howe R construction uses the fock Coinvariant Kernel highest Weight admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantKernelStableAndAdmissible.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantKernelStableAndAdmissible.lean#L40-L55

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweHighestWeightSupStableLeStatement
import Definitions.hex_64.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsSupCoinvariantsEqTopStatement
import Definitions.hex_4b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionsLieRationalWeightsCommuteStatement
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitaryStatement
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR MvPolynomial
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.fockCoinvariantKernel_highestWeight_admissible (P Q R S : ℕ) (x : ℂ) : AdmMod (fockAct2 P Q R S) (coinv P Q R S x) := by sorry
