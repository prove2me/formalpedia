-- Prove2me | solution 1 for QIT.cMatrix_rpow_tendsto_of_tendsto_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:50.581325+00:00
-- url     : https://prove2.me/submissions/e7012e8d-8fb0-463d-988f-2d82cf54601f

import Definitions.hex_c9.hex_3d.Def_QIT_States_Schatten
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

attribute [local instance] QIT.cMatrixNonUnitalCStarAlgebraForSchattenContinuity QIT.cMatrixCStarAlgebraForSchattenContinuity

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

open QIT

universe u v



variable {a : Type u} [Fintype a] [DecidableEq a]























namespace QIT.Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end QIT.Matrix








































































namespace QIT.State

variable {b : Type v} [Fintype b] [DecidableEq b]





end QIT.State























open scoped Matrix.Norms.L2Operator

theorem solution
    {X : Type*} {l : Filter X} {F : X → CMatrix a} {A : CMatrix a}
    {p : ℝ} (hp : 0 < p)
    (hF : Filter.Tendsto F l (nhds A))
    (hFpsd : ∀ᶠ x in l, (F x).PosSemidef)
    (hA : A.PosSemidef) :
    Filter.Tendsto (fun x => CFC.rpow (F x) p) l
      (nhds (CFC.rpow A p)) := by
  let f : ℝ≥0 → ℝ≥0 := fun x => x ^ p
  have hcontOn :
      ContinuousOn (fun A : CMatrix a => cfc f A)
        {A : CMatrix a | 0 ≤ A} := by
    exact ContinuousOn.cfc_nnreal_of_mem_nhdsSet
      (A := CMatrix a) (s := Set.univ) (f := f)
      (by simp)
      continuousOn_id
      (by intro x hx; exact hx)
      (by simpa [f] using
        (NNReal.continuousOn_rpow_const (s := Set.univ) (.inr hp.le)))
  have hcont := hcontOn.continuousWithinAt
    (by simpa using (Matrix.nonneg_iff_posSemidef.mpr hA))
  have hwithin : Filter.Tendsto F l
      (nhdsWithin A {A : CMatrix a | 0 ≤ A}) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hF, hFpsd.mono fun x hx => by
      simpa using (Matrix.nonneg_iff_posSemidef.mpr hx)⟩
  have hnn : Filter.Tendsto (fun x => cfc f (F x)) l (nhds (cfc f A)) :=
    hcont.tendsto.comp hwithin
  have hsource : cfc f A = CFC.rpow A p := by
    simp [f, CFC.rpow_def]
  have hevent : (fun x => cfc f (F x)) =ᶠ[l]
      (fun x => CFC.rpow (F x) p) := by
    filter_upwards [hFpsd] with x hx
    simp [f, CFC.rpow_def]
  rw [← hsource]
  exact hnn.congr' hevent
