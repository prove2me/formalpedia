-- Prove2me | solution 1 for Nonadditivity.Dilation.partner_holevo
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:41:04.255821+00:00
-- url     : https://prove2.me/submissions/fef46760-30cd-4cda-aaaf-f689fc8b3179

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_6a.hex_39.Def_CapacityGap_DilationCapacity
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Theorems.hex_a4.hex_bb.Thm_Nonadditivity_Dilation_expected_normalized_purity
import Theorems.hex_35.hex_37.Thm_Nonadditivity_SubsetCapacity_action
import Theorems.hex_5b.hex_63.Thm_Nonadditivity_SubsetCapacity_pair_holevo

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/









/-!
# Entropy and purity components of `nonadditivity.tex`

The results in the first sections are unconditional statements about finite
probability distributions and complex positive semidefinite matrices. Entropies
use natural logarithms. Divide by `Real.log 2` to obtain the paper's convention.

The Bell weight computation proves the Shannon entropy of the actual list of
weights. It does not claim to prove the quantum mixture entropy inequality,
the complementary-output entropy identity, or the Weyl extension theorem.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section















/-! ## Actual finite quantum density matrices -/

























































/-! ## Bell-mixture weights (the classical component of Lemma `bell`) -/









/-! ## The actual Bell-vector unitary identity -/







end

end Nonadditivity.Entropy

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# Conjugate channels and minimum output entropy

The conjugate input operation is a proved involution on actual density
matrices. Conjugate channels have identical output entropy ranges, so their
minimum output entropies agree. No entropy-preservation condition is assumed.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]





end Nonadditivity.Entropy

namespace Nonadditivity.Channels.KrausChannel

open scoped Matrix ComplexOrder
open Nonadditivity.Entropy

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ο] [DecidableEq ο] [Fintype κ]























end Nonadditivity.Channels.KrausChannel

end

/-! The Holevo converse for a public multiplier and a hidden interval sample. -/

noncomputable section
namespace Nonadditivity.Dilation

open Channels Entropy
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]



private theorem support_coefficient (hhp : h ≤ p) (a : (ZMod p)ˣ) (v : ZMod p) :
    ListMoment.coefficient h (Nonadditivity.Dilation.supportFlag hhp a).val v = coefficient h a v := by
  simp [ListMoment.coefficient, Nonadditivity.Dilation.supportFlag, symbols, symbolEmbedding, coefficient]

/-- The conjugated physical channel has the entropy of the unconjugated
channel on the conjugate input. The equivalence enumerates the actual
interval with the sender's hidden index. -/
private theorem conditional_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty d]
    (hh : 0 < h) (hhp : h ≤ p) (A : ι → (ZMod p)ˣ)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
    ((KrausChannel.uniformUnitary (fun r : ι → Fin h =>
      BellOutput.conjugateUnitary (U (word A r)))).output ρ).vonNeumann =
      ((SubsetCapacity.conditional hh (fun i => Nonadditivity.Dilation.supportFlag hhp (A i)) U).output ρ.conjugate).vonNeumann := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let L := fun i => Nonadditivity.Dilation.supportFlag hhp (A i)
  let E : (ι → Fin h) ≃ SubsetCapacity.Noise L := Equiv.piCongrRight fun i => symbolEquiv hhp (A i)
  let S := KrausChannel.uniformUnitary (fun r : ι → Fin h => BellOutput.conjugateUnitary (U (word A r)))
  let T := (SubsetCapacity.conditional hh L U).conjugate
  have same (r : ι → Fin h) : S.kraus r = T.kraus (E r) := by
    ext i j : 1
    change (Real.sqrt (1 / (Fintype.card (ι → Fin h) : ℝ)) : ℂ) * star ((U (word A r) : Matrix d d ℂ) i j) =
      star ((Real.sqrt (1 / (Fintype.card (SubsetCapacity.Noise L) : ℝ)) : ℂ) *
        ((U (fun k => ((E r) k).val) : Matrix d d ℂ) i j))
    rw [← Fintype.card_congr E, star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  have eq : S.output ρ = T.output ρ :=
    DensityMatrix.ext (KrausChannel.map_eq_of_kraus_equiv T S E.symm same ρ.matrix)
  change (S.output ρ).vonNeumann = _
  rw [eq]
  exact KrausChannel.conjugate_output_entropy_all _ _

/-- Jensen's inequality converts a mean normalized purity estimate for any
uniformly flagged ensemble into an upper bound on its mean entropy deficit. -/
private theorem mean_deficit {F : Type*} [Fintype F] [Nonempty F] [Nonempty d]
    (σ : F → DensityMatrix d) (R : ℝ)
    (purity : (∑ a, (Fintype.card d : ℝ) * (σ a).purity / (Fintype.card F : ℝ)) ≤ Real.exp R) :
    (∑ a, (Real.log (Fintype.card d) - (σ a).vonNeumann) / (Fintype.card F : ℝ)) ≤ R := by
  let w := SubsetCapacity.prob F
  let P (a : F) := (Fintype.card d : ℝ) * (σ a).purity
  have hw (a : F) : 0 < w a := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hp (a : F) : 0 < P a := mul_pos hd (σ a).purity_pos
  have bound : (∑ a, w a * P a) ≤ Real.exp R := by
    simpa only [w, P, SubsetCapacity.prob, div_eq_inv_mul] using purity
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := P)
    (fun a _ => (hw a).le) (SubsetCapacity.prob_sum F) (fun a _ => hp a)
  calc
    _ ≤ ∑ a, w a * Real.log (P a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [div_eq_inv_mul, show Real.log (P a) = _ from Real.log_mul hd.ne' (σ a).purity_pos.ne']
      exact mul_le_mul_of_nonneg_left (by linarith only [(σ a).vonNeumann_ge_neg_log_purity]) (hw a).le
    _ ≤ Real.log (∑ a, w a * P a) := jensen
    _ ≤ R := (Real.log_le_iff_le_exp (Finset.sum_pos (fun a _ => mul_pos (hw a) (hp a))
      Finset.univ_nonempty)).2 bound



end Nonadditivity.Dilation

end

/-! The Holevo converse for a public multiplier and a hidden interval sample. -/


open Nonadditivity
open Nonadditivity.Dilation

open Channels Entropy
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

theorem solution [Nonempty d] (hh : 0 < h) (hhp : h ≤ p)
    (S : PhysicalSprinkling.System p N d) (R : ℝ) (rad : ∀ ρ : DensityMatrix d,
      let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
      (∑ v, u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card *
        Complex.normSq (ρ.matrix * S.W v).trace) ≤ Real.exp R) :
    (partner hh S.U).holevo ≤ R := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  apply SubsetCapacity.pair_holevo _ R
  intro ρ
  simp_rw [conditional_entropy hh hhp]
  let L (A : Fin N → (ZMod p)ˣ) := fun i => Nonadditivity.Dilation.supportFlag hhp (A i)
  let σ := fun A => (SubsetCapacity.conditional hh (L A) S.U).output ρ.conjugate
  apply mean_deficit σ R
  have physical (A v) : ((σ A).matrix * S.W v).trace =
      (∏ i, coefficient h (A i) (v i)) * (ρ.conjugate.matrix * S.W v).trace := by
    simpa only [σ, KrausChannel.output_matrix, L, support_coefficient] using
      SubsetCapacity.action hh (L A) S.U S.W S.conj ρ.conjugate.matrix v
  have equality := expected_normalized_purity hh hhp S.W S.card S.orth ρ.conjugate σ physical
  simpa only [Fintype.card_fun, Nat.cast_pow] using equality.le.trans (rad ρ.conjugate)
