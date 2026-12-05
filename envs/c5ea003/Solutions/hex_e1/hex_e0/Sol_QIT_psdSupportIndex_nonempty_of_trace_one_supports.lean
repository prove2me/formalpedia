-- Prove2me | solution 1 for QIT.psdSupportIndex_nonempty_of_trace_one_supports
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:25.552852+00:00
-- url     : https://prove2.me/submissions/b7969c95-ce51-4670-9f53-37fb9b30307a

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





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity

theorem solution
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hMtr : M.trace = 1) (hSupport : Matrix.Supports M N) :
    Nonempty (psdSupportIndex N hN) := by
  classical
  by_contra hnon
  haveI : IsEmpty (psdSupportIndex N hN) := not_nonempty_iff.mp hnon
  have htrace :=
    psdSupportCompress_trace_of_supports
      (M := M) (N := N) hM hN hSupport
  have hzero : (psdSupportCompress N hN M).trace = 0 := by
    simp [Matrix.trace]
  have hone : (psdSupportCompress N hN M).trace = 1 := by
    calc
      (psdSupportCompress N hN M).trace = 0 := hzero
      _ = M.trace := by simpa using htrace
      _ = 1 := hMtr
  exact zero_ne_one (hzero.symm.trans hone)
