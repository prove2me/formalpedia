-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:41:17.317085+00:00
-- url     : https://prove2.me/submissions/9b8eedaa-4444-4183-831f-39349f19b062

import Definitions.hex_0e.hex_48.Def_QIT_Information_Renyi_FrankLieb_DPI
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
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
import Theorems.hex_67.hex_d7.Thm_QIT_State_sandwichedRenyiQ_tendsto_of_tendsto_posSemidef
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
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement















/-! ### Source regularization surface for singular PSD references -/





















omit [Fintype a] in
/-- The regularization path `σ + εI` converges to `σ` as `ε → 0+`. -/
theorem sandwichedRenyiReferenceRegularization_tendsto
    (σ : CMatrix a) :
    Filter.Tendsto (fun ε : ℝ => sandwichedRenyiReferenceRegularization σ ε)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds σ) := by
  simpa [sandwichedRenyiReferenceRegularization] using
    cMatrix_tendsto_add_pos_smul_one (A := σ)































































































































































































































end State

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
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















/-! ### Source regularization surface for singular PSD references -/

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (Φ : Channel a b)
    (α : ℝ) (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hQpos :
      0 < sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
        (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α) :
    Filter.Tendsto
      (sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve ρ hσ Φ α)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds
        (sandwichedRenyiPSDReferenceLowAlpha
          (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α)) := by
  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let σF : ℝ → CMatrix b := fun ε =>
    if hε : 0 ≤ ε then
      Φ.map (sandwichedRenyiReferenceRegularization σ ε)
    else
      Φ.map σ
  have hα_pos : 0 < α := by linarith
  have hs_pos : 0 < (1 - α) / (2 * α) := by
    exact div_pos (sub_pos.mpr hα_lt_one) (mul_pos two_pos hα_pos)
  have hσF_psd : ∀ ε, (σF ε).PosSemidef := by
    intro ε
    by_cases hε : 0 ≤ ε
    · simpa [σF, hε] using
        Φ.mapsPositive (sandwichedRenyiReferenceRegularization σ ε)
          (sandwichedRenyiReferenceRegularization_posSemidef hσ hε)
    · simpa [σF, hε] using Φ.mapsPositive σ hσ
  have hσF_tend : Filter.Tendsto σF l (nhds (Φ.map σ)) := by
    have hreg := sandwichedRenyiReferenceRegularization_tendsto (a := a) σ
    have hmap :
        Filter.Tendsto
          (fun ε : ℝ => Φ.map (sandwichedRenyiReferenceRegularization σ ε))
          l (nhds (Φ.map σ)) :=
      (LinearMap.continuous_of_finiteDimensional Φ.map).tendsto σ |>.comp hreg
    have hcongr :
        (fun ε : ℝ => Φ.map (sandwichedRenyiReferenceRegularization σ ε)) =ᶠ[l] σF := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_nonneg : 0 ≤ ε := le_of_lt hε
      simp [σF, hε_nonneg]
    exact Filter.Tendsto.congr' hcongr hmap
  have hQ_tend :
      Filter.Tendsto
        (fun ε => sandwichedRenyiQ (Φ.applyState ρ).matrix (σF ε)
          (Φ.applyState ρ).pos (hσF_psd ε) α)
        l
        (nhds
          (sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
            (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α)) :=
    sandwichedRenyiQ_tendsto_of_tendsto_posSemidef
      hα_pos hs_pos tendsto_const_nhds hσF_tend
      (fun _ => (Φ.applyState ρ).pos) hσF_psd
      (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ)
  have hlog_tend :
      Filter.Tendsto
        (fun ε => log2
          (sandwichedRenyiQ (Φ.applyState ρ).matrix (σF ε)
            (Φ.applyState ρ).pos (hσF_psd ε) α))
        l
        (nhds (log2
          (sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
            (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α))) := by
    have hraw := Filter.Tendsto.log hQ_tend (ne_of_gt hQpos)
    simpa [log2] using
      hraw.div tendsto_const_nhds (ne_of_gt (Real.log_pos one_lt_two))
  have hdiv_tend :
      Filter.Tendsto
        (fun ε =>
          (1 / (α - 1)) *
            log2
              (sandwichedRenyiQ (Φ.applyState ρ).matrix (σF ε)
                (Φ.applyState ρ).pos (hσF_psd ε) α))
        l
        (nhds
          ((1 / (α - 1)) *
            log2
              (sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
                (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α))) :=
    hlog_tend.const_mul (1 / (α - 1))
  have hcurve :
      (fun ε =>
          (1 / (α - 1)) *
            log2
              (sandwichedRenyiQ (Φ.applyState ρ).matrix (σF ε)
                (Φ.applyState ρ).pos (hσF_psd ε) α))
        =ᶠ[l]
      sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve ρ hσ Φ α := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_nonneg : 0 ≤ ε := le_of_lt hε
    simp [sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve,
      sandwichedRenyiPSDReferenceLowAlpha, σF, hε_nonneg]
  exact Filter.Tendsto.congr' hcurve hdiv_tend
