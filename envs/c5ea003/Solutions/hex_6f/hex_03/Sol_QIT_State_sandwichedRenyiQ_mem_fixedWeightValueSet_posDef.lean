-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_mem_fixedWeightValueSet_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:51:51.424548+00:00
-- url     : https://prove2.me/submissions/74f3a2a5-ccc6-4712-a9ce-2739074aa0c3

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
import Theorems.hex_01.hex_c2.Thm_QIT_State_frankLiebSourceSigmaTerm_eq_frankLieb_sigmaTerm
import Theorems.hex_6d.hex_08.Thm_QIT_State_sandwichedRenyiQInner_mul_sourceWeight_trace_re_eq
import Theorems.hex_13.hex_71.Thm_QIT_cMatrix_rpow_posDef_of_posDef
import Theorems.hex_d4.hex_85.Thm_QIT_psdTracePower_pos_of_ne_zero
import Theorems.hex_5b.hex_ee.Thm_QIT_psdTraceReverseHolderOptimizer_posDef
import Theorems.hex_be.hex_bf.Thm_QIT_psdTraceReverseHolderOptimizer_props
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



























end RpowContinuity








































































































namespace SchattenOrder



















end SchattenOrder









































































































/-- Full-rank input version of `psdTraceReverseHolderOptimizer_posDef`. -/
theorem psdTraceReverseHolderOptimizer_posDef_of_posDef
    {M : CMatrix a} (hM : M.PosSemidef) (hMdef : M.PosDef)
    {p : ℝ}
    (hSpos : 0 < psdTracePower M hM p) :
    (psdTraceReverseHolderOptimizer M hM p).PosDef :=
  psdTraceReverseHolderOptimizer_posDef hM hSpos (by
    intro i
    simpa using hMdef.eigenvalues_pos i)

































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]










































/-- Power-of-power reduction for positive-definite matrices and arbitrary
real exponents.

This is the positive-definite counterpart of
`cMatrix_rpow_rpow_of_nonneg`; it is needed for the Gour/Frank--Lieb
low-`α` Young optimizer, where the relevant exponent is negative. -/
theorem cMatrix_rpow_rpow_of_posDef
    {A : CMatrix a} (hA : A.PosDef)
    {r t s : ℝ} (hr_ne : r ≠ 0) (hrt : r * t = s) :
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A s := by
  calc
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A (r * t) := by
      exact CFC.rpow_rpow A r t hr_ne
        (ha := Matrix.PosDef.isStrictlyPositive hA)
    _ = CFC.rpow A s := by
      rw [hrt]





































end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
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





/-- In the strict low-`alpha` Frank--Lieb range, the Epstein exponent
`c = (1 - alpha) / alpha` is positive. -/
theorem sandwichedRenyiQ_frankLiebExponent_pos
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    0 < (1 - α) / α := by
  have hα_pos : 0 < α := by linarith
  exact div_pos (sub_pos.mpr hα_lt_one) hα_pos







/-- The matrix-level sandwiched Renyi `Q` inner operator is positive definite
for positive-definite inputs. -/
theorem sandwichedRenyiQInner_posDef
    {ρ σ : CMatrix a} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (α : ℝ) :
    (sandwichedRenyiQInner ρ σ α).PosDef := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  have hC : C.PosDef := by
    simpa [C] using cMatrix_rpow_posDef_of_posDef hσ s
  have hCstar : star C = C := hC.isHermitian.eq
  have hinner : (star C * ρ * C).PosDef := by
    rw [Matrix.IsUnit.posDef_star_left_conjugate_iff hC.isUnit]
    exact hρ
  rw [hCstar] at hinner
  simpa [sandwichedRenyiQInner, s, C] using hinner



/-- Definition bridge from matrix-level `sandwichedRenyiQ` to the PSD trace
power used by the Schatten variational API. -/
theorem sandwichedRenyiQ_eq_psdTracePower_QInner
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ) :
    sandwichedRenyiQ ρ σ hρ hσ α =
      psdTracePower (sandwichedRenyiQInner ρ σ α)
        (sandwichedRenyiQInner_posSemidef hρ hσ α) α := by
  unfold sandwichedRenyiQ sandwichedRenyiQInner psdTracePower
  rfl









































































































































































































































































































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
    [Nonempty a] {ρ σ : CMatrix a}
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α ∈
      sandwichedRenyiQFixedWeightValueSet ρ σ α := by
  let c : ℝ := (1 - α) / α
  let s : ℝ := c / 2
  let M : CMatrix a := sandwichedRenyiQInner ρ σ α
  let hM : M.PosSemidef := by
    simpa [M] using sandwichedRenyiQInner_posSemidef hρ.posSemidef hσ.posSemidef α
  let Q : ℝ := sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α
  let N : CMatrix a := psdTraceReverseHolderOptimizer M hM α
  let S : CMatrix a := CFC.rpow σ s
  let D : CMatrix a := CFC.rpow σ (-s)
  let W : CMatrix a := CFC.rpow N (-c)
  let H : CMatrix a := S * W * S
  have hα_pos : 0 < α := by linarith
  have hc_pos : 0 < c := by
    simpa [c] using sandwichedRenyiQ_frankLiebExponent_pos hα_half hα_lt_one
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hMdef : M.PosDef := by
    simpa [M] using sandwichedRenyiQInner_posDef hρ hσ α
  have hMne : M ≠ 0 := by
    intro hzero
    have htr : (0 : ℂ) < M.trace := Matrix.PosDef.trace_pos hMdef
    rw [hzero] at htr
    simp at htr
  have hQ_power_pos : 0 < psdTracePower M hM α :=
    psdTracePower_pos_of_ne_zero M hM hMne
  have hNdef : N.PosDef :=
    psdTraceReverseHolderOptimizer_posDef_of_posDef hM hMdef hQ_power_pos
  have hNpsd : N.PosSemidef := hNdef.posSemidef
  rcases psdTraceReverseHolderOptimizer_props hM hα_pos hQ_power_pos with
    ⟨_hN, hNtr, _hSupport, hattain⟩
  have hQ_eq_power : Q = psdTracePower M hM α := by
    simpa [Q, M] using
      sandwichedRenyiQ_eq_psdTracePower_QInner hρ.posSemidef hσ.posSemidef α
  have hQ_pos : 0 < Q := by
    simpa [hQ_eq_power] using hQ_power_pos
  have hschatten :
      ((M * CFC.rpow N (1 - 1 / α)).trace).re =
        Real.rpow Q (1 / α) := by
    have hnorm :
        psdSchattenPNorm M hM ⟨α, hα_pos⟩ = Real.rpow Q (1 / α) := by
      rw [psdSchattenPNorm, Internal.psdSchattenExpression, ← hQ_eq_power]
    exact hattain.symm.trans hnorm
  have hexp : -c = 1 - 1 / α := by
    dsimp [c]
    field_simp [ne_of_gt hα_pos]
    ring
  have hW_eq : W = CFC.rpow N (1 - 1 / α) := by
    simp [W, hexp]
  have hSdef : S.PosDef := by
    simpa [S] using cMatrix_rpow_posDef_of_posDef hσ s
  have hSstar : star S = S := hSdef.isHermitian.eq
  have hWdef : W.PosDef := by
    simpa [W] using cMatrix_rpow_posDef_of_posDef hNdef (-c)
  have hH : H.PosDef := by
    have hconj : (star S * W * S).PosDef := by
      rw [Matrix.IsUnit.posDef_star_left_conjugate_iff hSdef.isUnit]
      exact hWdef
    rwa [hSstar] at hconj
  have hDS : D * S = 1 := by
    simpa [D, S, s] using
      (CFC.rpow_neg_mul_rpow (a := σ) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  have hSD : S * D = 1 := by
    simpa [D, S, s] using
      (CFC.rpow_mul_rpow_neg (a := σ) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  have hDHD : D * H * D = W := by
    calc
      D * H * D = D * (S * W * S) * D := rfl
      _ = (D * S) * W * (S * D) := by
        simp [Matrix.mul_assoc]
      _ = W := by
        rw [hDS, hSD]
        simp
  have hx :
      ((ρ * H).trace).re = Real.rpow Q (1 / α) := by
    have htrace :=
      sandwichedRenyiQInner_mul_sourceWeight_trace_re_eq
        (a := a) (ρ := ρ) (σ := σ) (H := H) hσ
        (α := α) (c := c) (rfl : c = (1 - α) / α)
    have htraceD : ((M * (D * H * D)).trace).re = ((ρ * H).trace).re := by
      simpa [M, D, c] using htrace
    calc
      ((ρ * H).trace).re = ((M * (D * H * D)).trace).re := htraceD.symm
      _ = ((M * W).trace).re := by rw [hDHD]
      _ = ((M * CFC.rpow N (1 - 1 / α)).trace).re := by
        rw [hW_eq]
      _ = Real.rpow Q (1 / α) := hschatten
  have hy :
      frankLiebSourceSigmaTerm σ H c = 1 := by
    have hinner : (CFC.rpow σ (-(c / 2)) * H *
        CFC.rpow σ (-(c / 2))) = W := by
      simpa [D, s] using hDHD
    have hpowW : CFC.rpow W (-(1 / c)) = N := by
      have hr_ne : (-c : ℝ) ≠ 0 := neg_ne_zero.mpr hc_ne
      have hrt : (-c : ℝ) * (-(1 / c)) = (1 : ℝ) := by
        field_simp [hc_ne]
      calc
        CFC.rpow W (-(1 / c)) =
            CFC.rpow N (1 : ℝ) := by
              simpa [W] using
                cMatrix_rpow_rpow_of_posDef (A := N) hNdef hr_ne hrt
        _ = N := by
              exact CFC.rpow_one N
                (ha := Matrix.nonneg_iff_posSemidef.mpr hNdef.posSemidef)
    calc
      frankLiebSourceSigmaTerm σ H c =
          ((CFC.rpow (CFC.rpow σ (-(c / 2)) * H *
            CFC.rpow σ (-(c / 2))) (-(1 / c))).trace).re := rfl
      _ = ((CFC.rpow W (-(1 / c))).trace).re := by rw [hinner]
      _ = N.trace.re := by rw [hpowW]
      _ = 1 := hNtr
  have hfixed :
      frankLiebFixedWeightObjective ρ σ H α c = Q := by
    have hsource :
        frankLiebSourceFixedWeightObjective ρ σ H α c = Q := by
      unfold frankLiebSourceFixedWeightObjective
      calc
        ((ρ * H).trace).re ^ α * frankLiebSourceSigmaTerm σ H c ^ (1 - α) =
            (Real.rpow Q (1 / α)) ^ α * (1 : ℝ) ^ (1 - α) := by
              rw [hx, hy]
        _ = Q := by
              rw [show (Real.rpow Q (1 / α)) ^ α = Q by
                simpa [one_div] using
                  (Real.rpow_inv_rpow (le_of_lt hQ_pos) (ne_of_gt hα_pos))]
              simp
    have hsigma :
        frankLiebSourceSigmaTerm σ H c =
          (let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
          ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re) :=
      frankLiebSourceSigmaTerm_eq_frankLieb_sigmaTerm
        (a := a) (σ := σ) (H := H) hσ hH (c := c)
    have hobj :
        frankLiebSourceFixedWeightObjective ρ σ H α c =
          frankLiebFixedWeightObjective ρ σ H α c := by
      unfold frankLiebSourceFixedWeightObjective frankLiebFixedWeightObjective
      rw [hsigma]
    exact hobj.symm.trans hsource
  refine ⟨H, hH, ?_⟩
  simpa [c] using hfixed.symm
