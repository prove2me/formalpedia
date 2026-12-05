-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_unitary_conj
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:17.056097+00:00
-- url     : https://prove2.me/submissions/a5683f99-fc7f-44aa-814a-5f9f20e91c45

import Definitions.hex_b8.hex_cd.Def_QIT_Information_Renyi_Renyi
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_8e.hex_e4.Thm_QIT_cMatrix_rpow_conjStarAlgAut_nonneg

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Quantum Renyi divergences

Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
tensor-power additivity under `State.prod` (Kronecker product). This is the
FQAEP engine layer — the Renyi family is the workhorse of the finite-N AEP
and one-shot decoupling bounds.

The definitions expose positive-definite input witnesses and order-domain
witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
computationally used by `CFC.rpow`, but they keep downstream theorem
statements aligned with the mathematical domain.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

open QIT

universe u v



variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

















namespace QIT.Classical



end QIT.Classical

open QIT
open QIT.State

theorem solution
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (U : Matrix.unitaryGroup a ℂ) (α : ℝ)
    (hs_nonneg : 0 ≤ (1 - α) / (2 * α)) (hα_nonneg : 0 ≤ α) :
    sandwichedRenyiQ
        ((U : CMatrix a) * ρ * star (U : CMatrix a))
        ((U : CMatrix a) * σ * star (U : CMatrix a))
        (by simpa using posSemidef_unitary_conj hρ U⁻¹)
        (by simpa using posSemidef_unitary_conj hσ U⁻¹) α =
      sandwichedRenyiQ ρ σ hρ hσ α := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  let inner : CMatrix a := C * ρ * C
  have hσpow :
      CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s =
        (U : CMatrix a) * C * star (U : CMatrix a) := by
    simpa [C, Unitary.conjStarAlgAut_apply] using
      cMatrix_rpow_conjStarAlgAut_nonneg U hσ hs_nonneg
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  have hinner :
      CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s *
          ((U : CMatrix a) * ρ * star (U : CMatrix a)) *
          CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s =
        (U : CMatrix a) * inner * star (U : CMatrix a) := by
    rw [hσpow]
    calc
      ((U : CMatrix a) * C * star (U : CMatrix a)) *
          ((U : CMatrix a) * ρ * star (U : CMatrix a)) *
          ((U : CMatrix a) * C * star (U : CMatrix a)) =
          (U : CMatrix a) * C * (star (U : CMatrix a) * (U : CMatrix a)) *
            ρ * (star (U : CMatrix a) * (U : CMatrix a)) * C *
            star (U : CMatrix a) := by
            noncomm_ring
      _ = (U : CMatrix a) * C * 1 * ρ * 1 * C * star (U : CMatrix a) := by
            rw [hUstarU]
      _ = (U : CMatrix a) * inner * star (U : CMatrix a) := by
            simp [inner, Matrix.mul_assoc]
  have hC_hm : C.IsHermitian :=
    (QIT.renyi_cMatrix_rpow_posSemidef σ s).isHermitian
  have hinner_psd : inner.PosSemidef := by
    have h := Matrix.PosSemidef.conjTranspose_mul_mul_same hρ C
    rwa [hC_hm.eq] at h
  have hpow :
      CFC.rpow
          (CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s *
            ((U : CMatrix a) * ρ * star (U : CMatrix a)) *
            CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s) α =
        (U : CMatrix a) * CFC.rpow inner α * star (U : CMatrix a) := by
    rw [hinner]
    simpa [Unitary.conjStarAlgAut_apply] using
      cMatrix_rpow_conjStarAlgAut_nonneg U hinner_psd hα_nonneg
  have htrace :
      (CFC.rpow
          (CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s *
            ((U : CMatrix a) * ρ * star (U : CMatrix a)) *
            CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s) α).trace.re =
        (CFC.rpow inner α).trace.re := by
    rw [hpow]
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  unfold sandwichedRenyiQ
  change
    (CFC.rpow
      (CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s *
        ((U : CMatrix a) * ρ * star (U : CMatrix a)) *
        CFC.rpow ((U : CMatrix a) * σ * star (U : CMatrix a)) s) α).trace.re =
      (CFC.rpow inner α).trace.re
  rw [htrace]
