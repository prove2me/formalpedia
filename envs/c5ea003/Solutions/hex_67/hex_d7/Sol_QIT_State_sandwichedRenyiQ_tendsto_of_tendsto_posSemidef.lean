-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_tendsto_of_tendsto_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:39:56.573719+00:00
-- url     : https://prove2.me/submissions/4cfc961f-4a06-4ee5-abb2-3f8be42b5128

import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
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
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_2d.hex_1f.Thm_QIT_cMatrix_rpow_tendsto_of_tendsto_posSemidef
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    {X : Type*} {l : Filter X}
    {ρF σF : X → CMatrix a} {ρ σ : CMatrix a}
    {α : ℝ} (hα_pos : 0 < α)
    (hs_pos : 0 < (1 - α) / (2 * α))
    (hρF : Filter.Tendsto ρF l (nhds ρ))
    (hσF : Filter.Tendsto σF l (nhds σ))
    (hρFpsd : ∀ x, (ρF x).PosSemidef)
    (hσFpsd : ∀ x, (σF x).PosSemidef)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Filter.Tendsto
      (fun x => sandwichedRenyiQ (ρF x) (σF x)
        (hρFpsd x) (hσFpsd x) α)
      l
      (nhds (sandwichedRenyiQ ρ σ hρ hσ α)) := by
  let s : ℝ := (1 - α) / (2 * α)
  have hσpow :
      Filter.Tendsto (fun x => CFC.rpow (σF x) s) l
        (nhds (CFC.rpow σ s)) := by
    exact cMatrix_rpow_tendsto_of_tendsto_posSemidef
      (a := a) (p := s) (by simpa [s] using hs_pos)
      hσF (Filter.Eventually.of_forall hσFpsd) hσ
  have hinner :
      Filter.Tendsto
        (fun x => sandwichedRenyiQInner (ρF x) (σF x) α)
        l
        (nhds (sandwichedRenyiQInner ρ σ α)) := by
    have hmul :
        Filter.Tendsto
          (fun x => CFC.rpow (σF x) s * ρF x * CFC.rpow (σF x) s)
          l
          (nhds (CFC.rpow σ s * ρ * CFC.rpow σ s)) :=
      (hσpow.mul hρF).mul hσpow
    simpa [sandwichedRenyiQInner, s] using hmul
  have hinner_psd :
      ∀ x, (sandwichedRenyiQInner (ρF x) (σF x) α).PosSemidef :=
    fun x => sandwichedRenyiQInner_posSemidef (hρFpsd x) (hσFpsd x) α
  have htrace :=
    cMatrix_rpow_trace_re_tendsto_of_tendsto_posSemidef
      (a := a) (p := α) hα_pos hinner
      (Filter.Eventually.of_forall hinner_psd)
      (sandwichedRenyiQInner_posSemidef hρ hσ α)
  simpa [sandwichedRenyiQ, sandwichedRenyiQInner, s] using htrace
