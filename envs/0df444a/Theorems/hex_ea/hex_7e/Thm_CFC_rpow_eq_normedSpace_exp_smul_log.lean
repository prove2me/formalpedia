-- Prove2me | Theorems.hex_ea.hex_7e.Thm_CFC_rpow_eq_normedSpace_exp_smul_log
-- name    : CFC.rpow_eq_normedSpace_exp_smul_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:14.455173+00:00
-- url     : https://prove2.me/theorems/ea7ee13a-9ff2-5c30-82d8-3a092cc9aa4c
-- title:
--   CFC: rpow eq normed Space exp smul log
-- statement:
--   For a strictly positive operator, the real power equals the Banach-algebra
--       exponential of the scaled logarithm: `a ^ s = exp (s • log a)`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L44-L59
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L44-L59

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem CFC.rpow_eq_normedSpace_exp_smul_log {a : B ℋ} (ha : IsStrictlyPositive a) (s : ℝ) :
    CFC.rpow a s = NormedSpace.exp (s • CFC.log a) := by sorry
