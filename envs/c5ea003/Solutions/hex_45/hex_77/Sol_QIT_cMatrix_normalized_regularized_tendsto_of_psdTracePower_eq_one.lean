-- Prove2me | solution 1 for QIT.cMatrix_normalized_regularized_tendsto_of_psdTracePower_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:40:50.733137+00:00
-- url     : https://prove2.me/submissions/017b4027-a024-4165-b7f3-cf5a5ccae6ed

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
import Theorems.hex_9b.hex_88.Thm_QIT_cMatrix_rpow_trace_re_tendsto_add_pos_smul_one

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

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]























namespace Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end Matrix








































































namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator























omit [Fintype a] in
/-- The right-regularization path `A + ε I` tends to `A` as `ε → 0+`. -/
theorem cMatrix_tendsto_add_pos_smul_one
    {A : CMatrix a} :
    Filter.Tendsto (fun ε : ℝ => A + ε • (1 : CMatrix a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds A) := by
  have hcont : Continuous fun ε : ℝ => A + ε • (1 : CMatrix a) := by
    fun_prop
  simpa using (hcont.continuousWithinAt (x := (0 : ℝ))
    (s := Set.Ioi (0 : ℝ))).tendsto



end RpowContinuity








































































































namespace SchattenOrder



















end SchattenOrder











































































































































end

end QIT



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
    {B : CMatrix a} (hB : B.PosSemidef) {q : ℝ} (hq : 0 < q)
    (hBq : psdTracePower B hB q = 1) :
    Filter.Tendsto
      (fun δ : ℝ =>
        let Bδ : CMatrix a := B + δ • (1 : CMatrix a)
        let scale : ℝ := ((CFC.rpow Bδ q).trace.re) ^ (-(1 / q))
        scale • Bδ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds B) := by
  have htrace := cMatrix_rpow_trace_re_tendsto_add_pos_smul_one hB hq
  have hscale : Filter.Tendsto
      (fun δ : ℝ => ((CFC.rpow (B + δ • (1 : CMatrix a)) q).trace.re) ^
        (-(1 / q)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (-(1 / q))) (1 : ℝ) :=
      Real.continuousAt_rpow_const 1 (-(1 / q)) (Or.inl one_ne_zero)
    have htrace_one : Filter.Tendsto
        (fun ε : ℝ => (trace (CFC.rpow (B + ε • (1 : CMatrix a)) q)).re)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) := by
      have hBq' : (trace (B ^ q)).re = (1 : ℝ) := by
        simpa [psdTracePower] using hBq
      simpa [hBq'] using htrace
    simpa using hcont.tendsto.comp htrace_one
  have hpath := cMatrix_tendsto_add_pos_smul_one (A := B)
  simpa using hscale.smul hpath
