-- Prove2me | Theorems.hex_f2.hex_0d.Thm_weighted_reverse_young_finset
-- name    : weighted_reverse_young_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:16.414145+00:00
-- url     : https://prove2.me/theorems/f20d9d4a-d5cf-533f-90f4-418b6e6179df
-- title:
--   weighted reverse young finset: weighted reverse young finset
-- statement:
--   Weighted reverse Young inequality with doubly stochastic coefficients.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L341-L365
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L341-L365

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing

theorem weighted_reverse_young_finset {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r s : ℝ) (hr : r < 0) (hs0 : 0 < s) (hs1 : s < 1) (hrs : 1 / r + 1 / s = 1)
    (x : ι → ℝ) (y : κ → ℝ) (c : ι → κ → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, (∑ j, c i j) = 1) (hcol : ∀ j, (∑ i, c i j) = 1) :
    (∑ i, x i ^ r) / r + (∑ j, y j ^ s) / s
      ≤ ∑ i, ∑ j, x i * y j * c i j := by sorry
