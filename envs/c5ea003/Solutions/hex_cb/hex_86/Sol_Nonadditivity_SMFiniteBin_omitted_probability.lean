-- Prove2me | solution 1 for Nonadditivity.SMFiniteBin.omitted_probability
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:58.653549+00:00
-- url     : https://prove2.me/submissions/7b339fed-fd5e-48c7-99b2-6fd717e63e18

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite single-coordinate tests on the original mask, in bits. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 ≤ l) (hl' : l < 1) :
    (∀ j : (Fin m → Bool) × Fin m, 0 ≤ omittedWeight l j) ∧
      (∑ j : (Fin m → Bool) × Fin m, omittedWeight l j) = 1 := by
  have hd : 0 < (m:ℝ)*(1-l) := mul_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr hl')
  refine ⟨fun j => div_nonneg ?_ hd.le, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun i _ => by cases j.1 i <;> simp [hl, sub_nonneg.mpr hl'.le]
  · have mass : ∑ b : Fin m → Bool, Tilt.maskMass l b = 1 := by
      simpa [Tilt.maskMass] using Tilt.supportSurvival l (∅ : Finset (Fin m))
    have marginal (i : Fin m) :
        (∑ b : Fin m → Bool, if b i then 0 else Tilt.maskMass l b) = 1-l := by
      have retained : (∑ b : Fin m → Bool, Tilt.maskMass l b * (if b i then 1 else 0)) = l := by
        simpa [Tilt.maskMass] using Tilt.supportSurvival l ({i} : Finset (Fin m))
      have flip (b : Fin m → Bool) : (if b i then 0 else Tilt.maskMass l b) =
          Tilt.maskMass l b - Tilt.maskMass l b * (if b i then 1 else 0) := by
        cases b i <;> simp
      simp only [flip, Finset.sum_sub_distrib, mass, retained]
    simp only [omittedWeight, ← Finset.sum_div, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_self hd.ne']
