-- Prove2me | solution 1 for QIT.cMatrix_rpow_trace_re_tendsto_add_pos_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:39:56.607251+00:00
-- url     : https://prove2.me/submissions/02c04c76-1f00-4176-96bc-716a47198d5a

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
import Theorems.hex_2d.hex_1f.Thm_QIT_cMatrix_rpow_tendsto_of_tendsto_posSemidef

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

















/-- The real trace of a positive matrix power is continuous along
PSD-constrained convergent filters. -/
theorem cMatrix_rpow_trace_re_tendsto_of_tendsto_posSemidef
    {X : Type*} {l : Filter X} {F : X → CMatrix a} {A : CMatrix a}
    {p : ℝ} (hp : 0 < p)
    (hF : Filter.Tendsto F l (nhds A))
    (hFpsd : ∀ᶠ x in l, (F x).PosSemidef)
    (hA : A.PosSemidef) :
    Filter.Tendsto (fun x => ((CFC.rpow (F x) p).trace).re) l
      (nhds ((CFC.rpow A p).trace.re)) := by
  have hpow := cMatrix_rpow_tendsto_of_tendsto_posSemidef hp hF hFpsd hA
  have htraceCont : Continuous fun M : CMatrix a => M.trace :=
    Continuous.matrix_trace continuous_id
  exact (Complex.continuous_re.tendsto _).comp (htraceCont.tendsto _ |>.comp hpow)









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
    {A : CMatrix a} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto
      (fun ε : ℝ => ((CFC.rpow (A + ε • (1 : CMatrix a)) p).trace).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((CFC.rpow A p).trace.re)) := by
  have hpath : Filter.Tendsto (fun ε : ℝ => A + ε • (1 : CMatrix a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds A) := by
    have hcont : Continuous fun ε : ℝ => A + ε • (1 : CMatrix a) := by
      fun_prop
    simpa using (hcont.continuousWithinAt (x := (0 : ℝ))
      (s := Set.Ioi (0 : ℝ))).tendsto
  have hpsd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (A + ε • (1 : CMatrix a)).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact cMatrix_posSemidef_add_nonneg_smul_one_posSemidef hA hε.le
  exact cMatrix_rpow_trace_re_tendsto_of_tendsto_posSemidef hp hpath hpsd hA
