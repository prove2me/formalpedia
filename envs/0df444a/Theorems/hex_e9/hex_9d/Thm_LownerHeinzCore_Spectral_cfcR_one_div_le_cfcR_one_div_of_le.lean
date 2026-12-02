-- Prove2me | Theorems.hex_e9.hex_9d.Thm_LownerHeinzCore_Spectral_cfcR_one_div_le_cfcR_one_div_of_le
-- name    : LownerHeinzCore.Spectral.cfcR_one_div_le_cfcR_one_div_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:24.351471+00:00
-- url     : https://prove2.me/theorems/e99db5d0-9af3-5eb9-89fb-4b8b31889272
-- title:
--   Spectral: cfc R one div le cfc R one div of le
-- statement:
--   Spectral-order antitonicity of the reciprocal functional calculus.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L46-L51
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L46-L51

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_1d.hex_ae.Thm_LownerHeinzCore_cfcR_one_div_le_cfcR_one_div_of_le

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.Spectral.cfcR_one_div_le_cfcR_one_div_of_le {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ 1 / x) A ≤ cfcR (fun x : ℝ ↦ 1 / x) B := by sorry
