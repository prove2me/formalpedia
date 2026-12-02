-- Prove2me | Theorems.hex_fd.hex_bc.Thm_LownerHeinzCore_OperatorConvexAll_eq_zero
-- name    : LownerHeinzCore.OperatorConvexAll.eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:22.131747+00:00
-- url     : https://prove2.me/theorems/fdbcbae3-8efc-5e12-8468-50070db13221
-- title:
--   Operator Convex All: eq zero
-- statement:
--   Uniform unrestricted operator convexity forces the zero function.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L81-L83
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L81-L83

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
open scoped ComplexOrder

theorem LownerHeinzCore.OperatorConvexAll.eq_zero {f : ℝ → ℝ} (hf : OperatorConvexAll.{u} f) : f = 0 := by sorry
