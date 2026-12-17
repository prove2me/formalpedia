-- Prove2me | Theorems.hex_f3.hex_09.Thm_GlobalTheory_HSAmp_BergProof_sum_eq_dot
-- name    : GlobalTheory.HSAmp.BergProof.sum_eq_dot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:28:44.958008+00:00
-- url     : https://prove2.me/theorems/f309a5a0-51c6-5557-addf-6adbf3619d1a
-- title:
--   Berg Proof: sum eq dot
-- statement:
--   The Berg Proof construction uses the sum eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BergmanFunctionTotalMassExtremal.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BergmanFunctionTotalMassExtremal.lean#L9-L12

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSum
import Definitions.hex_05.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BergmanFunctionTotalMassExtremal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.BergProof

theorem GlobalTheory.HSAmp.BergProof.sum_eq_dot {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) (w : ι → ℂ) :
    ∑ i, ∑ j, H j i * (w i * (starRingEnd ℂ) (w j)) = star w ⬝ᵥ (H *ᵥ w) := by sorry
