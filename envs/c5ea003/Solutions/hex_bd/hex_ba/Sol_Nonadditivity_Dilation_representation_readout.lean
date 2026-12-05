-- Prove2me | solution 1 for Nonadditivity.Dilation.representation_readout
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:15:30.177227+00:00
-- url     : https://prove2.me/submissions/ffb137e6-ce3d-4cf9-9f11-10e4619a676a

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_fc.hex_91.Thm_Nonadditivity_Dilation_bell_output_law
import Theorems.hex_6f.hex_5a.Thm_Nonadditivity_Dilation_readoutLaw_information

/-! The flagged Bell measurement for the actual mask and dilation
channels and its exact one-use classical mutual information in bits. -/

noncomputable section
namespace Nonadditivity.Dilation

open Entropy Channels Finset
open scoped Matrix Classical



/-- A state diagonal in the measurement basis has the indicated Born
probabilities for that very measurement. -/
theorem basisProbability_eq_of_diagonal {O : Type*} [Fintype O] [DecidableEq O]
    (D : unitary (Matrix O O ℂ)) (ρ : DensityMatrix O) (q : O → ℝ)
    (out : ρ.matrix = (D : Matrix O O ℂ) * Matrix.diagonal (fun x => (q x : ℂ)) * (star D : Matrix O O ℂ))
    (o : O) : basisProbability D ρ o = q o := by
  let U : Matrix O O ℂ := D
  have inv : star U * U = 1 := Unitary.coe_star_mul_self D
  have cancel (Y : Matrix O O ℂ) : star U * (U * Y * star U) * U = Y := by
    calc _ = ((star U * U) * Y) * (star U * U) := by simp only [Matrix.mul_assoc]
         _ = Y := by rw [inv, Matrix.one_mul, Matrix.mul_one]
  change ((star U * ρ.matrix * U) o o).re = _
  change ρ.matrix = U * _ * star U at out
  rw [out, cancel, Matrix.diagonal_apply_eq, Complex.ofReal_re]







variable {p h m : ℕ} [Fact p.Prime]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ



variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (X : CoreTensor.Representation B d)



end Nonadditivity.Dilation

end

/-! The flagged Bell measurement for the actual mask and dilation
channels and its exact one-use classical mutual information in bits. -/


open Nonadditivity
open Nonadditivity.Dilation

open Entropy Channels Finset
open scoped Matrix Classical











variable {p h m : ℕ} [Fact p.Prime]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ



variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (X : CoreTensor.Representation B d)

theorem solution (two : (2 : ZMod p) ≠ 0)
    (hd : Fintype.card G = Fintype.card d * Fintype.card d)
    (hh : 0 < h) (hhp : h ≤ p) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let U := DualMask.displacement B ha hn X
    let W := fun y : G => (U y : Matrix d d ℂ)
    let e := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
    let orth := displacement_orthogonal B ha hn X
    let T := readoutChannel l lo hi hh U e
    let law := fun a o => basisProbability (BellDecode.basis W orth e) (T.output (BellColumns.input W orth a)) o
    (∀ a o, law a o = readoutLaw hhp l a o) ∧
      uniformInformationBits law = (m : ℝ)*l*Real.log ((p : ℝ)/h)/Real.log 2 := by
  let U := DualMask.displacement B ha hn X
  let W := fun y : G => (U y : Matrix d d ℂ)
  let e := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  let orth := displacement_orthogonal B ha hn X
  let T := readoutChannel l lo hi hh U e
  let D : unitary (Matrix ((M × F) × G) ((M × F) × G) ℂ) := BellDecode.basis W orth e
  let law := fun a o => basisProbability D (T.output (BellColumns.input W orth a)) o
  change (∀ a o, law a o = _) ∧ uniformInformationBits law = _
  choose phase unit mul using (SprinklingChart.system B ha hn two X hd).mul
  have adj (a : G) : (W a)ᴴ = W (-a) := by
    change (X.W (-DualMask.dual B hn a))ᴴ = X.W (-DualMask.dual B hn (-a))
    rw [← X.adjoint, map_neg]
  have born (a o) : law a o = readoutLaw hhp l a o := by
    exact basisProbability_eq_of_diagonal D _ (readoutLaw hhp l a)
      (bell_output_law U W (fun _ => rfl) phase mul unit adj orth e hh hhp l lo hi a) o
  refine ⟨born, ?_⟩
  rw [show law = readoutLaw hhp l from funext (fun a => funext (born a))]
  exact readoutLaw_information hh hhp l
