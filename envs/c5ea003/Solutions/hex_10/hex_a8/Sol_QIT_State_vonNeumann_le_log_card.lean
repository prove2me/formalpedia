-- Prove2me | solution 1 for QIT.State.vonNeumann_le_log_card
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:58.540321+00:00
-- url     : https://prove2.me/submissions/c668bd00-29d7-436a-80eb-ac78ea74e351

import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/















/-!
# Quantum entropy

Von Neumann entropy (spectral-sum), quantum relative entropy, conditional
entropy, and conditional mutual information. The trace norm is defined in
`QIT.States.TraceNorm.Distance`. Entropy is defined via the
eigenvalue sum (0 log 0 := 0 convention), avoiding the CFC.log eigenvalue-0
boundary. Relative entropy is exposed in bits, matching the base-2 entropy
convention used by conditional entropy and conditional mutual information.
The source definitions are registered from [Tomamichel2015FiniteResources,
renyi.tex:679-693], [Tomamichel2015FiniteResources, cond.tex:28-39], and
[SutterFawziRenner2015Recovery, universalRecMap.tex:166-169].
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]











/-! ## Order-theoretic logarithm transport

Supremum/infimum transport lemmas for `log2` and positive scaling on the
real line, consumed by the smooth-entropy endpoint characterizations. -/

section Log2OrderTransport

open Set











end Log2OrderTransport



namespace State

















/-- Eigenvalues of a state sum to one. -/
private lemma eigenvalue_sum (ρ : State a) :
    ∑ i, ρ.pos.isHermitian.eigenvalues i = 1 := by
  have hc : (∑ i, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) = 1 := by
    exact ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
  exact Complex.ofReal_injective (by simpa using hc)









/-- For x >= 0, x * Real.log x >= x - 1. -/
private lemma xlog_self_ge_sub_one {x : ℝ} (hx : 0 ≤ x) :
    x * Real.log x ≥ x - 1 := by
  rcases lt_or_eq_of_le hx with h | h
  · have hl := Real.one_sub_inv_le_log_of_pos h
    nlinarith [hl, mul_inv_cancel₀ (ne_of_gt h)]
  · rw [← h]
    norm_num











variable {b : Type v} [Fintype b] [DecidableEq b]







variable {c : Type w} [Fintype c] [DecidableEq c]















end State



namespace State



end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/















/-!
# Quantum entropy

Von Neumann entropy (spectral-sum), quantum relative entropy, conditional
entropy, and conditional mutual information. The trace norm is defined in
`QIT.States.TraceNorm.Distance`. Entropy is defined via the
eigenvalue sum (0 log 0 := 0 convention), avoiding the CFC.log eigenvalue-0
boundary. Relative entropy is exposed in bits, matching the base-2 entropy
convention used by conditional entropy and conditional mutual information.
The source definitions are registered from [Tomamichel2015FiniteResources,
renyi.tex:679-693], [Tomamichel2015FiniteResources, cond.tex:28-39], and
[SutterFawziRenner2015Recovery, universalRecMap.tex:166-169].
-/



open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

open QIT

universe u v w



variable {a : Type u} [Fintype a] [DecidableEq a]











/-! ## Order-theoretic logarithm transport

Supremum/infimum transport lemmas for `log2` and positive scaling on the
real line, consumed by the smooth-entropy endpoint characterizations. -/

section Log2OrderTransport

open Set











end Log2OrderTransport



open QIT
open QIT.State

theorem solution (ρ : State a) :
    vonNeumann ρ ≤ log2 (Fintype.card a) := by
  let hH : ρ.matrix.IsHermitian := ρ.pos.isHermitian
  have hnonneg (i : a) : 0 ≤ hH.eigenvalues i := ρ.pos.eigenvalues_nonneg i
  have hsum : ∑ i, hH.eigenvalues i = 1 := eigenvalue_sum ρ
  have hcard_pos : 0 < Fintype.card a := by
    by_contra hcard
    have hcard_zero : Fintype.card a = 0 := Nat.eq_zero_of_not_pos hcard
    haveI : IsEmpty a := Fintype.card_eq_zero_iff.mp hcard_zero
    have hsum_zero : ∑ i, hH.eigenvalues i = 0 := by simp
    have : (0 : ℝ) = 1 := hsum_zero.symm.trans hsum
    norm_num at this
  have hnreal : (0 : ℝ) < Fintype.card a := Nat.cast_pos.mpr hcard_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Key identity: xlog2(x) * Real.log 2 = x * Real.log x for x >= 0
  have hxlog2_mul (x : ℝ) (hx : 0 ≤ x) : xlog2 x * Real.log 2 = x * Real.log x := by
    by_cases h : x = 0
    · simp [xlog2, h]
    · simp only [xlog2, if_neg h, log2]
      field_simp [ne_of_gt hlog2_pos]
  -- Suffices: vonNeumann ρ * Real.log 2 ≤ Real.log n
  -- Because: vonNeumann ≤ log2 n = Real.log n / Real.log 2
  --   iff (le_div_iff₀ hlog2_pos): vonNeumann * Real.log 2 ≤ Real.log n
  rw [show log2 (Fintype.card a) = Real.log (Fintype.card a) / Real.log 2 from rfl]
  rw [le_div_iff₀ hlog2_pos]
  -- Goal: vonNeumann ρ * Real.log 2 ≤ Real.log (Fintype.card a)
  -- vonNeumann = -(∑ xlog2(λᵢ))
  -- So vonNeumann * Real.log 2 = -(∑ xlog2(λᵢ)) * Real.log 2 = -(∑ xlog2(λᵢ) * Real.log 2)
  have hvn_mul : vonNeumann ρ * Real.log 2 =
      -∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i) := by
    rw [vonNeumann]
    calc
      (-(∑ i, xlog2 (hH.eigenvalues i))) * Real.log 2
          = -((∑ i, xlog2 (hH.eigenvalues i)) * Real.log 2) := by ring
      _ = -(∑ i, xlog2 (hH.eigenvalues i) * Real.log 2) := by
        rw [Finset.sum_mul]
      _ = -∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact hxlog2_mul _ (hnonneg i)
  rw [hvn_mul]
  -- Now: -(∑ λᵢ ln λᵢ) ≤ Real.log n
  -- KL divergence: ∑ λᵢ * ln(λᵢ * n) ≥ 0, which expands to ∑ λᵢ ln λᵢ ≥ -ln n
  -- So -(∑ λᵢ ln λᵢ) ≤ ln n
  -- Prove KL ≥ 0 via: λᵢ * ln(λᵢ * n) ≥ λᵢ - 1/n for each i
  have hKL : 0 ≤ ∑ i, hH.eigenvalues i
      * Real.log (hH.eigenvalues i * ↑(Fintype.card a)) := by
    have hbound : ∀ i, hH.eigenvalues i
        * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
        ≥ hH.eigenvalues i - 1 / ↑(Fintype.card a) := by
      intro i
      by_cases hl : hH.eigenvalues i = 0
      · simp [hl, Real.log_zero]
      · have hlpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hnonneg i) (Ne.symm hl)
        have hprod : 0 < hH.eigenvalues i * ↑(Fintype.card a) :=
          mul_pos hlpos hnreal
        have hxi := xlog_self_ge_sub_one (le_of_lt hprod)
        have : hH.eigenvalues i * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
            ≥ hH.eigenvalues i - 1 / ↑(Fintype.card a) := by
          have hdiv :
              (hH.eigenvalues i * ↑(Fintype.card a) - 1) / ↑(Fintype.card a)
                ≤ (hH.eigenvalues i * ↑(Fintype.card a)
                    * Real.log (hH.eigenvalues i * ↑(Fintype.card a)))
                    / ↑(Fintype.card a) :=
            div_le_div_of_nonneg_right hxi (le_of_lt hnreal)
          calc
            hH.eigenvalues i - 1 / ↑(Fintype.card a)
                = (hH.eigenvalues i * ↑(Fintype.card a) - 1)
                    / ↑(Fintype.card a) := by
                    field_simp [ne_of_gt hnreal]
            _ ≤ (hH.eigenvalues i * ↑(Fintype.card a)
                    * Real.log (hH.eigenvalues i * ↑(Fintype.card a)))
                    / ↑(Fintype.card a) := hdiv
            _ = hH.eigenvalues i
                    * Real.log (hH.eigenvalues i * ↑(Fintype.card a)) := by
                    field_simp [ne_of_gt hnreal]
        exact this
    calc (0 : ℝ)
        = ∑ i, (hH.eigenvalues i - 1 / ↑(Fintype.card a)) := by
          rw [Finset.sum_sub_distrib]
          rw [hsum, Finset.sum_const]
          simp
          field_simp [ne_of_gt hnreal]
          ring
      _ ≤ ∑ i, hH.eigenvalues i
          * Real.log (hH.eigenvalues i * ↑(Fintype.card a)) :=
        Finset.sum_le_sum (fun i _ => hbound i)
  have hexpand_KL : ∑ i, hH.eigenvalues i
      * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
    = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
      + Real.log ↑(Fintype.card a) := by
    calc
      ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
          = ∑ i, (hH.eigenvalues i * Real.log (hH.eigenvalues i)
              + hH.eigenvalues i * Real.log ↑(Fintype.card a)) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hl : hH.eigenvalues i = 0
            · simp [hl, Real.log_zero]
            · have hlpos : 0 < hH.eigenvalues i :=
                lt_of_le_of_ne (hnonneg i) (Ne.symm hl)
              rw [Real.log_mul (ne_of_gt hlpos) (ne_of_gt hnreal)]
              ring
      _ = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
          + ∑ i, hH.eigenvalues i * Real.log ↑(Fintype.card a) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
          + (∑ i, hH.eigenvalues i) * Real.log ↑(Fintype.card a) := by
            rw [Finset.sum_mul]
      _ = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
          + Real.log ↑(Fintype.card a) := by
            rw [hsum]
            ring
  -- From KL: sum λᵢ ln λᵢ ≥ -ln n
  linarith [hKL, hexpand_KL]
