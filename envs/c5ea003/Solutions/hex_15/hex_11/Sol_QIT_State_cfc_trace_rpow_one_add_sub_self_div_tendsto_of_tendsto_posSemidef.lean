-- Prove2me | solution 1 for QIT.State.cfc_trace_rpow_one_add_sub_self_div_tendsto_of_tendsto_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:49.677123+00:00
-- url     : https://prove2.me/submissions/db19b1b7-8d25-43a1-9fb7-0884cbbec285

import Definitions.hex_de.hex_da.Def_QIT_Information_Renyi_RenyiDPI_TraceLogBridge
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Theorems.hex_f5.hex_b4.Thm_QIT_State_tendstoUniformlyOn_rpow_one_add_sub_self_div_mul_log_Icc

attribute [local instance] QIT.cMatrixCStarAlgebraForRelativeEntropyDPI

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Finite-dimensional states

Density states are positive semidefinite complex matrices with trace one.
Product states are represented by Kronecker products, matching tensor-product
state notation in the source material [Tomamichel2015FiniteResources,
prelim.tex:38-43], product-state usage in [Wilde2011Qst,
qit-notes.tex:7294-7299], and IID factorization in [Wilde2011Qst,
qit-notes.tex:1888-1920].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section



namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



/-- A normalized finite-dimensional state has a nonempty index type. -/
theorem nonempty (rho : State a) : Nonempty a := by
  classical
  by_contra h
  haveI : IsEmpty a := not_nonempty_iff.mp h
  have htrace := rho.trace_eq_one
  simp [Matrix.trace] at htrace































/-! The identity tensor matrix is a state-level building block used by
conditional entropy definitions. -/



















variable [Fintype c] [DecidableEq c]

































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/













/-!
# Sandwiched Renyi alpha-to-one trace-log bridge

High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
endpoint bridge declarations for sandwiched Renyi.
-/



open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

open QIT

universe u v





open QIT
open QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution
    {F : Real -> CMatrix a} (rho : State a)
    (hF :
      Filter.Tendsto F (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds rho.matrix))
    (hFpsd :
      ∀ᶠ p : Real in nhdsWithin (0 : Real) (Set.Ioi 0), (F p).PosSemidef) :
    Filter.Tendsto
      (fun p : Real =>
        ((cfc (fun x : Real => (x ^ (1 + p) - x) / p) (F p)).trace).re)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds ((cfc (fun x : Real => x * Real.log x) rho.matrix).trace).re) := by
  haveI : Nonempty a := rho.nonempty
  let M : Real := ‖rho.matrix‖ + 2
  let S : Set Real := Set.Icc (0 : Real) M
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hMnonneg : 0 ≤ M := le_of_lt hMpos
  let G : Real -> (Real →ᵤ[{S}] Real) := fun p =>
    UniformOnFun.ofFun {S} (fun x : Real => (x ^ (1 + p) - x) / p)
  let G0 : Real →ᵤ[{S}] Real :=
    UniformOnFun.ofFun {S} (fun x : Real => x * Real.log x)
  have hGunif :
      TendstoUniformlyOn
        (fun p : Real => fun x : Real => (x ^ (1 + p) - x) / p)
        (fun x : Real => x * Real.log x)
        (nhdsWithin (0 : Real) (Set.Ioi 0)) S := by
    simpa [S] using
      (tendstoUniformlyOn_rpow_one_add_sub_self_div_mul_log_Icc
        (M := M) hMnonneg)
  have hG : Filter.Tendsto G (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds G0) := by
    rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
    intro s hs
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    simpa [G, G0, UniformOnFun.toFun_ofFun] using hGunif
  let pair : Real -> (Real →ᵤ[{S}] Real) × CMatrix a := fun p => (G p, F p)
  let pair0 : (Real →ᵤ[{S}] Real) × CMatrix a := (G0, rho.matrix)
  have hpair : Filter.Tendsto pair (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds pair0) := by
    simpa [pair, pair0, nhds_prod_eq] using hG.prodMk hF
  let domain : Set ((Real →ᵤ[{S}] Real) × CMatrix a) :=
    {f : Real →ᵤ[{S}] Real | ContinuousOn (UniformOnFun.toFun {S} f) S} ×ˢ
      {A : CMatrix a | IsSelfAdjoint A ∧ spectrum Real A ⊆ S}
  have hG0cont : ContinuousOn (UniformOnFun.toFun {S} G0) S := by
    simpa [G0, UniformOnFun.toFun_ofFun] using
      Real.continuous_mul_log.continuousOn
  have hspec_rho : spectrum Real rho.matrix ⊆ S := by
    intro x hx
    constructor
    · exact spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr rho.pos) hx
    · have hxabs : |x| ≤ ‖rho.matrix‖ := by
        simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx
      have hxle : x ≤ ‖rho.matrix‖ := le_trans (le_abs_self x) hxabs
      dsimp [S, M]
      linarith
  have hpair0_mem : pair0 ∈ domain := by
    constructor
    · exact hG0cont
    · constructor
      · exact Matrix.IsHermitian.isSelfAdjoint rho.pos.isHermitian
      · exact hspec_rho
  have hevent_domain : ∀ᶠ p : Real in nhdsWithin (0 : Real) (Set.Ioi 0),
      pair p ∈ domain := by
    have hclose : ∀ᶠ p : Real in nhdsWithin (0 : Real) (Set.Ioi 0),
        dist (F p) rho.matrix < 1 := by
      exact hF (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hFpsd, hclose] with p hp_pos hp_psd hp_close
    constructor
    · dsimp [pair, G, domain]
      have hpowCont :
          ContinuousOn (fun x : Real => x ^ (1 + p)) S :=
        (Real.continuous_rpow_const (by
          have hp_gt : 0 < p := hp_pos
          linarith)).continuousOn
      exact hpowCont.sub continuousOn_id |>.div_const p
    · constructor
      · exact Matrix.IsHermitian.isSelfAdjoint hp_psd.isHermitian
      · intro x hx
        constructor
        · exact spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hp_psd) hx
        · have hxabs : |x| ≤ ‖F p‖ := by
            simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx
          have hnorm_le : ‖F p‖ < ‖rho.matrix‖ + 1 := by
            have hdist_norm : ‖F p - rho.matrix‖ < 1 := by
              simpa [dist_eq_norm] using hp_close
            have := norm_le_norm_add_norm_sub' (F p) rho.matrix
            nlinarith
          have hxle : x < ‖rho.matrix‖ + 1 :=
            lt_of_le_of_lt (le_trans (le_abs_self x) hxabs) hnorm_le
          dsimp [S, M]
          linarith
  have hwithin : Filter.Tendsto pair
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhdsWithin pair0 domain) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hpair, hevent_domain⟩
  have hcont :=
    (continuousOn_cfc_setProd (A := CMatrix a) (s := S) isCompact_Icc).continuousWithinAt
      hpair0_mem
  have hcfc : Filter.Tendsto
      (fun p : Real => cfc (UniformOnFun.toFun {S} (G p)) (F p))
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds (cfc (UniformOnFun.toFun {S} G0) rho.matrix)) := by
    simpa [pair, pair0] using hcont.tendsto.comp hwithin
  have htraceCont : Continuous fun M : CMatrix a => M.trace :=
    Continuous.matrix_trace continuous_id
  have htrace :=
    (Complex.continuous_re.tendsto _).comp (htraceCont.tendsto _ |>.comp hcfc)
  simpa [G, G0, UniformOnFun.toFun_ofFun] using htrace
