-- Prove2me | Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
-- name    : QIT_Information_Renyi_FrankLieb_Concavity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:06:06.647279+00:00
-- url     : https://prove2.me/theorems/768bd24f-992a-59a2-8f36-f3214e05c832
-- title:
--   Frank--Lieb concavity support
-- statement:
--   Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
--
--   Matrix-level sandwiched Renyi inner operator `σ^((1 - α) / (2 * α)) ρ σ^((1 - α) / (2 * α))`.  This is the PSD input used in the Frank--Lieb low-`α` reverse-Holder variational step before applying Lieb concavity. The matrix-level sandwiched Renyi `Q` inner operator is PSD for PSD inputs. The mixed `rho` input in the binary joint-concavity statement is PSD.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/Concavity.lean

import Definitions.hex_51.hex_83.Def_QIT_Information_Renyi_FrankLieb_Variational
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
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement









/-- Matrix-level sandwiched Renyi inner operator
`σ^((1 - α) / (2 * α)) ρ σ^((1 - α) / (2 * α))`.

This is the PSD input used in the Frank--Lieb low-`α` reverse-Holder
variational step before applying Lieb concavity. -/
def sandwichedRenyiQInner (ρ σ : CMatrix a) (α : ℝ) : CMatrix a :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ s
  C * ρ * C

/-- The matrix-level sandwiched Renyi `Q` inner operator is PSD for PSD inputs. -/
theorem sandwichedRenyiQInner_posSemidef
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ) :
    (sandwichedRenyiQInner ρ σ α).PosSemidef := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  have hC : C.PosSemidef := by
    simpa [C] using cMatrix_rpow_posSemidef (A := σ) (s := s) hσ
  have hCstar : star C = C := hC.isHermitian.eq
  have hinner : (star C * ρ * C).PosSemidef :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same hρ C
  rw [hCstar] at hinner
  simpa [sandwichedRenyiQInner, s, C] using hinner























omit [Fintype a] [DecidableEq a] in
/-- The mixed `rho` input in the binary joint-concavity statement is PSD. -/
theorem sandwichedRenyiQ_rho_mix_posSemidef
    {ρ₁ ρ₂ : CMatrix a} (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cMatrixConvexCombination t ρ₁ ρ₂).PosSemidef :=
  cMatrixConvexCombination_posSemidef hρ₁ hρ₂ ht0 ht1

omit [Fintype a] [DecidableEq a] in
/-- The mixed `sigma` input in the binary joint-concavity statement is PSD. -/
theorem sandwichedRenyiQ_sigma_mix_posSemidef
    {σ₁ σ₂ : CMatrix a} (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cMatrixConvexCombination t σ₁ σ₂).PosSemidef :=
  cMatrixConvexCombination_posSemidef hσ₁ hσ₂ ht0 ht1













/-- Gour's source-shaped low-`α` sigma term.

For `c = (1 - α) / α`, this is the second trace term in the
Young variational formula from `BookQRT.tex`, lines 12066--12070:
`Tr[(σ^(-c/2) H σ^(-c/2))^(-1/c)]`. -/
def frankLiebSourceSigmaTerm (σ H : CMatrix a) (c : ℝ) : ℝ :=
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  ((CFC.rpow (D * H * D) (-(1 / c))).trace).re

/-- Gour's source-shaped fixed-weight low-`α` objective before rewriting the
second term by the `LL*`/`L*L` spectral identity. -/
def frankLiebSourceFixedWeightObjective
    (ρ σ H : CMatrix a) (α c : ℝ) : ℝ :=
  (((ρ * H).trace).re ^ α) *
    (frankLiebSourceSigmaTerm σ H c ^ (1 - α))





















/-- Fixed-weight Frank--Lieb variational objective.

For a fixed positive-definite weight `H`, this is the source-shaped term
`(Tr ρH)^α * Tr[(H^{-1/2} σ^c H^{-1/2})^{1/c}]^{1-α}` appearing in the
low-`α` reverse-Holder bridge after setting `c = (1 - α) / α`. -/
def frankLiebFixedWeightObjective
    (ρ σ H : CMatrix a) (α c : ℝ) : ℝ :=
  let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
  (((ρ * H).trace).re ^ α) *
    (((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re ^ (1 - α))



















































/-- Fixed-weight Frank--Lieb variational values for the low-`alpha`
sandwiched `Q` functional.

The intended bridge is that `sandwichedRenyiQ` is the infimum over these
positive-definite weights.  Keeping this value set explicit lets the
Frank--Lieb concavity theorem feed the later `sInf` step without assuming
joint concavity of `Q` itself. -/
def sandwichedRenyiQFixedWeightValueSet
    (ρ σ : CMatrix a) (α : ℝ) : Set ℝ :=
  {y | ∃ H : CMatrix a, H.PosDef ∧
    y = frankLiebFixedWeightObjective ρ σ H α ((1 - α) / α)}









































































































/-- Package the PSD witnesses for `sandwichedRenyiQ` into a pair-valued
function.  The `if` keeps the function total on the ambient matrix product
space so that Mathlib's `ConcaveOn.le_map_sum` can be reused for finite
twirling averages. -/
noncomputable def sandwichedRenyiQPair (α : ℝ)
    (p : CMatrix a × CMatrix a) : ℝ := by
  classical
  exact
    if hp : p.1.PosSemidef ∧ p.2.PosSemidef then
      sandwichedRenyiQ p.1 p.2 hp.1 hp.2 α
    else
      0





/-- The PSD domain for the pair-valued `Q` functional. -/
def sandwichedRenyiQPSDDomain : Set (CMatrix a × CMatrix a) :=
  {p | p.1.PosSemidef ∧ p.2.PosSemidef}





omit [Fintype a] [DecidableEq a] in
theorem cMatrix_finset_weightedSum_posSemidef
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (A : ι → CMatrix a)
    (hA : ∀ i ∈ s, (A i).PosSemidef)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, (w i : ℂ) • A i).PosSemidef := by
  classical
  revert hA hw_nonneg
  refine Finset.induction_on s ?_ ?_
  · simpa using (Matrix.PosSemidef.zero : (0 : CMatrix a).PosSemidef)
  · intro i s his hsind hA hw_nonneg
    rw [Finset.sum_insert his]
    have hwi : (0 : ℂ) ≤ (w i : ℂ) := by
      exact_mod_cast hw_nonneg i (Finset.mem_insert_self i s)
    exact Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul (hA i (Finset.mem_insert_self i s))
        hwi)
      (hsind
        (fun j hj => hA j (Finset.mem_insert_of_mem hj))
        (fun j hj => hw_nonneg j (Finset.mem_insert_of_mem hj)))











/-- The real signs used for the finite diagonal-sign twirl. -/
def boolSignComplex (x : Bool) : ℂ :=
  if x then -1 else 1

@[simp] theorem boolSignComplex_false : boolSignComplex false = 1 := rfl

@[simp] theorem boolSignComplex_true : boolSignComplex true = -1 := rfl

@[simp] theorem boolSignComplex_not (x : Bool) :
    boolSignComplex (!x) = - boolSignComplex x := by
  cases x <;> simp [boolSignComplex]

@[simp] theorem boolSignComplex_star (x : Bool) :
    star (boolSignComplex x) = boolSignComplex x := by
  cases x <;> simp [boolSignComplex]

@[simp] theorem boolSignComplex_sq (x : Bool) :
    boolSignComplex x * boolSignComplex x = 1 := by
  cases x <;> simp [boolSignComplex]

/-- Diagonal `±1` unitary used to dephase the right tensor factor. -/
def diagonalSignUnitary {b : Type v} [Fintype b] [DecidableEq b]
    (ε : b → Bool) : Matrix.unitaryGroup b ℂ :=
  ⟨Matrix.diagonal fun j => boolSignComplex (ε j), by
    constructor
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext j j'
      by_cases h : j = j'
      · subst j'
        simp
      · simp [h]
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext j j'
      by_cases h : j = j'
      · subst j'
        simp
      · simp [h]⟩

@[simp] theorem diagonalSignUnitary_coe {b : Type v} [Fintype b] [DecidableEq b]
    (ε : b → Bool) :
    (diagonalSignUnitary ε : CMatrix b) =
      Matrix.diagonal fun j => boolSignComplex (ε j) := rfl



/-- Flipping one Boolean coordinate negates the corresponding sign. -/
def flipBoolCoordinate {b : Type v} [DecidableEq b] (j : b) :
    (b → Bool) ≃ (b → Bool) where
  toFun ε := Function.update ε j (!(ε j))
  invFun ε := Function.update ε j (!(ε j))
  left_inv ε := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [Function.update, hk]
  right_inv ε := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [Function.update, hk]

@[simp] theorem flipBoolCoordinate_self {b : Type v} [DecidableEq b]
    (j : b) (ε : b → Bool) :
    flipBoolCoordinate j ε j = !(ε j) := by
  simp [flipBoolCoordinate]

@[simp] theorem flipBoolCoordinate_ne {b : Type v} [DecidableEq b]
    {j k : b} (hjk : k ≠ j) (ε : b → Bool) :
    flipBoolCoordinate j ε k = ε k := by
  simp [flipBoolCoordinate, Function.update, hjk]









/-- Permutation unitary for a finite basis permutation.  The convention is
`U e_k = e_{π k}`. -/
def permutationUnitary {b : Type v} [Fintype b] [DecidableEq b]
    (π : Equiv.Perm b) : Matrix.unitaryGroup b ℂ :=
  ⟨fun j k => if π j = k then 1 else 0, by
    constructor
    · ext j j'
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply]
      by_cases hjj' : j = j'
      · subst j'
        refine (Finset.sum_eq_single (π.symm j) ?_ ?_).trans ?_
        · intro k _ hk
          by_cases hkj : k = π.symm j
          · exact False.elim (hk hkj)
          · have hne : π k ≠ j := by
              intro h
              apply hkj
              simpa using congrArg π.symm h
            simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
        · simp
      · rw [if_neg hjj']
        refine Finset.sum_eq_zero ?_
        intro k _
        by_cases hkj : k = π.symm j
        · subst k
          simp [hjj']
        · have hne : π k ≠ j := by
            intro h
            apply hkj
            simpa using congrArg π.symm h
          simp [hne]
    · ext j j'
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply]
      by_cases hjj' : j = j'
      · subst j'
        refine (Finset.sum_eq_single (π j) ?_ ?_).trans ?_
        · intro k _ hk
          by_cases hkj : k = π j
          · exact False.elim (hk hkj)
          · have hne : π j ≠ k := fun h => hkj h.symm
            simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
        · simp
      · rw [if_neg hjj']
        refine Finset.sum_eq_zero ?_
        intro k _
        by_cases hkj : k = π j
        · subst k
          have hne : ¬π j' = π j := fun h => hjj' (π.injective h.symm)
          simp [hne]
        · have hne : π j ≠ k := fun h => hkj h.symm
          simp [hne]⟩

@[simp] theorem permutationUnitary_coe {b : Type v} [Fintype b] [DecidableEq b]
    (π : Equiv.Perm b) :
    (permutationUnitary π : CMatrix b) = fun j k => if π j = k then 1 else 0 := rfl























end State

end

end QIT


