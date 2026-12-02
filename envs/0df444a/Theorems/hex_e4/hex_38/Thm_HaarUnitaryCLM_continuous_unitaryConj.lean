-- Prove2me | Theorems.hex_e4.hex_38.Thm_HaarUnitaryCLM_continuous_unitaryConj
-- name    : HaarUnitaryCLM.continuous_unitaryConj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:46.05642+00:00
-- url     : https://prove2.me/theorems/e43835bd-b8ab-55c4-8345-06e436d32ba5
-- title:
--   Haar Unitary CLM: continuous unitary Conj
-- statement:
--   Unitary conjugation on continuous endomorphisms is continuous.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L100-L104
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L100-L104

import Mathlib.Algebra.Central.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d4.hex_ed.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction_IntegralJensen
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorCFC
open MeasureTheory MeasureTheory.Measure
open GeneralizedPerspectiveFunction
open scoped ComplexOrder TensorProduct
open HaarUnitaryCLM
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem HaarUnitaryCLM.continuous_unitaryConj (X : B ℋ) :
    Continuous (fun u : unitary (B ℋ) =>
      (u : B ℋ) * X * star (u : B ℋ)) := by sorry
