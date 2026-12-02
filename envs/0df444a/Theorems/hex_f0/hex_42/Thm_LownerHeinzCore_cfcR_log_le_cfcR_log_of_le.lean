-- Prove2me | Theorems.hex_f0.hex_42.Thm_LownerHeinzCore_cfcR_log_le_cfcR_log_of_le
-- name    : LownerHeinzCore.cfcR_log_le_cfcR_log_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:43.490607+00:00
-- url     : https://prove2.me/theorems/f04252e3-7068-5be2-81d0-f938f15fcea8
-- title:
--   Lowner Heinz Core: cfc R log le cfc R log of le
-- statement:
--   The logarithm functional calculus is monotone on the positive spectrum.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L234-L239
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L234-L239

import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.cfcR_log_le_cfcR_log_of_le {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ Real.log x) B ≤ cfcR (fun x : ℝ ↦ Real.log x) A := by sorry
