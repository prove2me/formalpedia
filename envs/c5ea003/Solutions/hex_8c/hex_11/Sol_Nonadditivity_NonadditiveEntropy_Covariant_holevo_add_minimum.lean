-- Prove2me | solution 1 for Nonadditivity.NonadditiveEntropy.Covariant.holevo_add_minimum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:23.110614+00:00
-- url     : https://prove2.me/submissions/c1eefc47-110b-49aa-b604-bc7190a3c0fd

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_85.hex_c6.Thm_Nonadditivity_FlagEntropy_range_holevo
import Theorems.hex_7e.hex_fa.Thm_Nonadditivity_NonadditiveEntropy_ErrorBasis_orbit_average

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
# Ensembles of actual quantum states

Every average below is proved positive semidefinite and trace one. The
Holevo quantity is a supremum over normalized finite ensembles of states in
the specified output set. Entropies use natural logarithms.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]













end Nonadditivity.Entropy

namespace Nonadditivity.StateEnsembles

open Entropy
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]








































end Nonadditivity.StateEnsembles

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/






/-!
# Entropy monotonicity under diagonal pinching

These statements concern genuine finite complex density matrices and their
spectrally defined von Neumann entropy. The pinching inequality is derived
from the spectral theorem, unitarity, and scalar Jensen's inequality; it is
not supplied as a hypothesis.
-/

namespace Nonadditivity.EntropyMixtures

open scoped BigOperators ComplexOrder ComplexConjugate Matrix
open Nonadditivity.Entropy

noncomputable section















































end

end Nonadditivity.EntropyMixtures

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/



/-! # Holevo superadditivity for genuine tensor-product channels

Product ensembles give the information sum, using the proved entropy identity
for actual product density matrices. No entropy or Holevo additivity premise is
used. Basis changes and Kraus relabeling preserve the Holevo supremum.
-/

noncomputable section

namespace Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace StateEnsembles

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]



def Ensemble.ofFinite {α : Type*} [Fintype α] {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) : Ensemble outputs where
  size := Fintype.card α
  weight := p ∘ (Fintype.equivFin α).symm
  weight_nonneg := fun a => hp ((Fintype.equivFin α).symm a)
  weight_sum := ((Fintype.equivFin α).symm.sum_comp p).trans hsum
  state := ρ ∘ (Fintype.equivFin α).symm
  state_mem := fun a => hρ ((Fintype.equivFin α).symm a)

theorem Ensemble.ofFinite_average {α : Type*} [Fintype α]
    {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) :
    (Ensemble.ofFinite p hp hsum ρ hρ).average = DensityMatrix.mixture p hp hsum ρ := by
  apply DensityMatrix.ext
  exact (Fintype.equivFin α).symm.sum_comp (fun a => (p a : ℂ) • (ρ a).matrix)

theorem Ensemble.ofFinite_information {α : Type*} [Fintype α]
    {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) :
    (Ensemble.ofFinite p hp hsum ρ hρ).information =
      (DensityMatrix.mixture p hp hsum ρ).vonNeumann - ∑ a, p a * (ρ a).vonNeumann := by
  unfold Ensemble.information
  rw [Ensemble.ofFinite_average]
  congr 1
  exact (Fintype.equivFin α).symm.sum_comp (fun a => p a * (ρ a).vonNeumann)













end StateEnsembles

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]



















end Channels.KrausChannel
end Nonadditivity

end

/-! The Holevo quantity and minimum output entropy of a channel covariant
under a complete orthogonal family of input unitaries. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]



namespace ErrorBasis









end ErrorBasis

variable {o k : Type*} [Fintype o] [DecidableEq o] [Nonempty o] [Fintype k]



omit [Nonempty d] [Fintype G] [Nonempty G] [Nonempty o] in
theorem Covariant.output {T : KrausChannel d o k} {B : ErrorBasis d G} {V}
    (cov : Covariant T B V) (ρ : DensityMatrix d) (a : G) :
    T.output (ρ.unitaryConjugate (B.U a)) = (T.output ρ).unitaryConjugate (V a) := by
  apply DensityMatrix.ext
  change (∑ i, T.kraus i * ((B.U a : Matrix d d ℂ) * ρ.matrix * (B.U a : Matrix d d ℂ)ᴴ) *
      (T.kraus i)ᴴ) =
    (V a : Matrix o o ℂ) * (∑ i, T.kraus i * ρ.matrix * (T.kraus i)ᴴ) * (V a : Matrix o o ℂ)ᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨c, hc, eq⟩ := cov a i
  have step : T.kraus i * ((B.U a : Matrix d d ℂ) * ρ.matrix * (B.U a : Matrix d d ℂ)ᴴ) *
        (T.kraus i)ᴴ =
      (T.kraus i * (B.U a : Matrix d d ℂ)) * ρ.matrix * (T.kraus i * (B.U a : Matrix d d ℂ))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [step, eq]
  have cancel : star c * c = 1 := by rw [mul_comm, Complex.star_def, Complex.mul_conj, hc]; norm_num
  simp only [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul, cancel,
    one_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]



end Nonadditivity.NonadditiveEntropy

end

/-! The Holevo quantity and minimum output entropy of a channel covariant
under a complete orthogonal family of input unitaries. -/


open Nonadditivity
open Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]



namespace Nonadditivity.NonadditiveEntropy.ErrorBasis









end Nonadditivity.NonadditiveEntropy.ErrorBasis

variable {o k : Type*} [Fintype o] [DecidableEq o] [Nonempty o] [Fintype k]

theorem solution {T : KrausChannel d o k} {B : ErrorBasis d G} {V}
    (cov : Covariant T B V) :
    T.holevo + T.minimumEntropy = (T.output (maximallyMixed d)).vonNeumann := by
  let w (_ : G) := 1 / (Fintype.card G : ℝ)
  have wpos : ∀ a, 0 ≤ w a := fun _ => by dsimp [w]; positivity
  have wsum : ∑ a, w a = 1 := by simp [w, Fintype.card_ne_zero]
  let S := (T.output (maximallyMixed d)).vonNeumann
  have orbit (ρ : DensityMatrix d) :
      (T.output ρ).vonNeumann ≤ S ∧ S - (T.output ρ).vonNeumann ≤ T.holevo := by
    let s a := T.output (ρ.unitaryConjugate (B.U a))
    have inRange a : s a ∈ T.outputs := ⟨_, rfl⟩
    have mean : DensityMatrix.mixture w wpos wsum s = T.output (maximallyMixed d) := by
      rw [← B.orbit_average ρ]
      apply DensityMatrix.ext
      change (∑ a, (w a : ℂ) • T.linearMap _) = T.linearMap (∑ a, (w a : ℂ) • _)
      simp only [map_sum, map_smul]
    have entropy a : (s a).vonNeumann = (T.output ρ).vonNeumann := by
      rw [show s a = _ from cov.output ρ a, DensityMatrix.unitaryConjugate_entropy]
    have signalSum : ∑ a, w a * (s a).vonNeumann = (T.output ρ).vonNeumann := by
      simp_rw [entropy]
      rw [← Finset.sum_mul, wsum, one_mul]
    have upper := EntropyMixtures.densityMatrix_mixture_entropy_concave w wpos wsum s
    rw [signalSum, mean] at upper
    refine ⟨upper, ?_⟩
    let E := Ensemble.ofFinite w wpos wsum s inRange
    have info := Ensemble.ofFinite_information w wpos wsum s inRange
    rw [signalSum, mean] at info
    exact info.symm.le.trans (le_csSup (information_bddAbove T.outputs) ⟨E, rfl⟩)
  have upper := FlagEntropy.range_holevo T T.minimumEntropy S (fun ρ =>
    ⟨minimumEntropy_le (show T.output ρ ∈ T.outputs from ⟨ρ, rfl⟩), (orbit ρ).1⟩)
  have lower : S - T.holevo ≤ T.minimumEntropy := by
    apply le_csInf (T.outputs_nonempty.image _)
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    linarith only [(orbit ρ).2]
  change _ = S
  linarith
