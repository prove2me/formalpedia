-- Prove2me | Theorems.hex_fe.hex_50.Thm_LownerHeinzCore_Spectral_operatorConcaveOn_rpow_Ici
-- name    : LownerHeinzCore.Spectral.operatorConcaveOn_rpow_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:03.50746+00:00
-- url     : https://prove2.me/theorems/fe50e3c6-5faf-54c2-8e8b-c9d389ec4c87
-- title:
--   Spectral: operator Concave On rpow Ici
-- statement:
--   Spectral-order version of `LownerHeinzCore.operatorConcaveOn_rpow_Ici`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L126-L129
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L126-L129

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_04.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_rpow_Ici

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33

theorem LownerHeinzCore.Spectral.operatorConcaveOn_rpow_Ici : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
