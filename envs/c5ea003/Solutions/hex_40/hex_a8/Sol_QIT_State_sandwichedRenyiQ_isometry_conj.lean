-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_isometry_conj
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:25.85392+00:00
-- url     : https://prove2.me/submissions/7acf3d00-2902-47b5-98d2-cd5346c0b9fa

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
import Theorems.hex_e9.hex_6f.Thm_QIT_cMatrix_rpow_isometry_conj
import Theorems.hex_1f.hex_dc.Thm_QIT_psdTracePower_isometry_conj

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
    {r : Type v} [Fintype r] [DecidableEq r]
    (V : Matrix r a ℂ) (hV : Matrix.conjTranspose V * V = (1 : CMatrix a))
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ)
    (hs_pos : 0 < (1 - α) / (2 * α)) (hα_pos : 0 < α) :
    sandwichedRenyiQ
        (V * ρ * Matrix.conjTranspose V)
        (V * σ * Matrix.conjTranspose V)
        (hρ.mul_mul_conjTranspose_same V)
        (hσ.mul_mul_conjTranspose_same V) α =
      sandwichedRenyiQ ρ σ hρ hσ α := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  have hσpow :
      CFC.rpow (V * σ * Matrix.conjTranspose V) s =
        V * C * Matrix.conjTranspose V := by
    simpa [C, s] using
      cMatrix_rpow_isometry_conj V hσ hV (s := s) hs_pos
  have hC : C.PosSemidef := by
    simpa [C] using cMatrix_rpow_posSemidef (A := σ) (s := s) hσ
  have hCstar : star C = C := hC.isHermitian.eq
  have hinnerPSD : (C * ρ * C).PosSemidef := by
    have h := Matrix.PosSemidef.conjTranspose_mul_mul_same hρ C
    have hCct : Matrix.conjTranspose C = C := by
      simpa [Matrix.star_eq_conjTranspose] using hCstar
    rw [hCct] at h
    simpa [Matrix.mul_assoc] using h
  have hinner :
      CFC.rpow (V * σ * Matrix.conjTranspose V) s *
          (V * ρ * Matrix.conjTranspose V) *
          CFC.rpow (V * σ * Matrix.conjTranspose V) s =
        V * (C * ρ * C) * Matrix.conjTranspose V := by
    rw [hσpow]
    calc
      (V * C * Matrix.conjTranspose V) *
            (V * ρ * Matrix.conjTranspose V) *
            (V * C * Matrix.conjTranspose V) =
          V * C * (Matrix.conjTranspose V * V) * ρ *
            (Matrix.conjTranspose V * V) * C * Matrix.conjTranspose V := by
            simp [Matrix.mul_assoc]
      _ = V * C * (1 : CMatrix a) * ρ *
            (1 : CMatrix a) * C * Matrix.conjTranspose V := by
            rw [hV]
      _ = V * (C * ρ * C) * Matrix.conjTranspose V := by
            simp [Matrix.mul_assoc]
  unfold sandwichedRenyiQ
  dsimp only
  rw [hinner]
  exact psdTracePower_isometry_conj V hinnerPSD hV hα_pos
