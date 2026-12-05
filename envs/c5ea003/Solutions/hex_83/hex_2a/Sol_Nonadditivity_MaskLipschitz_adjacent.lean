-- Prove2me | solution 1 for Nonadditivity.MaskLipschitz.adjacent
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:10.594478+00:00
-- url     : https://prove2.me/submissions/cf77f949-d731-4ef9-9421-69c3cd4acf5d

import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_5e.hex_e0.Thm_Nonadditivity_ExteriorTwirl_uniform_pullback
import Theorems.hex_96.hex_da.Thm_Nonadditivity_MaskIntersection_compose

namespace Nonadditivity.MaskChains
end Nonadditivity.MaskChains

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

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
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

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

/-! One retained coordinate changes the physical deficit by between zero
and log p nats, since forgetting it averages just p conjugate states. -/
noncomputable section
namespace Nonadditivity.MaskLipschitz
open Channels Entropy
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

omit [Nonempty d] in
theorem uniform_cost {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : G → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    let b := (KrausChannel.uniformUnitary U).output ρ
    ρ.vonNeumann ≤ b.vonNeumann ∧ b.vonNeumann ≤ ρ.vonNeumann + Real.log (Fintype.card G) := by
  let w (_ : G) : ℝ := 1/(Fintype.card G:ℝ)
  have pos (x) : 0 ≤ w x := by dsimp [w]; positivity
  have hs : ∑ x, w x=1 := by simp [w,Fintype.card_ne_zero]
  let a (i : G) := ρ.unitaryConjugate (U i)
  have eq : (KrausChannel.uniformUnitary U).output ρ = DensityMatrix.mixture w pos hs a := by
    apply DensityMatrix.ext
    change (KrausChannel.randomUnitary _ _ _ U).map ρ.matrix=_
    rw [KrausChannel.randomUnitary_map]
    simp only [DensityMatrix.mixture_matrix,a,DensityMatrix.unitaryConjugate,Matrix.star_eq_conjTranspose,w]
  have same : ∑ x, w x*(a x).vonNeumann = ρ.vonNeumann := by
    simp only [a,DensityMatrix.unitaryConjugate_entropy,← Finset.sum_mul,hs,one_mul]
  have lo := EntropyMixtures.densityMatrix_mixture_entropy_concave w pos hs a
  have hi := EntropyMixtures.densityMatrix_mixture_entropy_upper w pos hs a
  dsimp only
  rw [eq, same] at *
  exact ⟨lo,by linarith only [hi,shannon_le_log_card w pos hs]⟩





end Nonadditivity.MaskLipschitz

end

/-! One retained coordinate changes the physical deficit by between zero
and log p nats, since forgetting it averages just p conjugate states. -/

open Nonadditivity
open Nonadditivity.MaskLipschitz
open Channels Entropy
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    let s := fun (v : Bool) => ((MaskAction.conditionalChannel (Function.update b i v) U).output ρ).vonNeumann
    0 ≤ s false - s true ∧ s false - s true ≤ Real.log p := by
  let a (j : Fin m) := decide (j ≠ i)
  let s (v : Bool) := (MaskAction.conditionalChannel (Function.update b i v) U).output ρ
  let u (t : ZMod p) := U (Pi.single i t)
  let split := (Equiv.funSplitAt i (ZMod p)).trans (Equiv.prodComm _ _)
  have pi (y : Fin m → ZMod p) : MaskAction.erase a y = Pi.single i (split y).2 := by
    funext j
    by_cases h : j=i
    · subst j; simp [MaskAction.erase,a,split,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [MaskAction.erase,a,h]
  have same : (fun y => U (MaskAction.erase a y)) = fun y => u (split y).2 :=
    funext fun y => congrArg U (pi y)
  have comp : (fun j => a j && Function.update b i true j) = Function.update b i false := by
    funext j; by_cases hj : j=i
    · subst j; simp [a]
    · simp [a,hj,Function.update_of_ne]
  have eq := MaskIntersection.compose U W hcard horth hconj a (Function.update b i true) ρ
  rw [comp] at eq
  have matrixEq := congrArg DensityMatrix.matrix eq
  change (KrausChannel.uniformUnitary _).map (s true).matrix = (s false).matrix at matrixEq
  rw [same,ExteriorTwirl.uniform_pullback] at matrixEq
  have eq' : (KrausChannel.uniformUnitary u).output (s true) = s false := DensityMatrix.ext matrixEq
  have bound := uniform_cost u (s true)
  dsimp only at bound
  rw [eq',ZMod.card] at bound
  change 0 ≤ (s false).vonNeumann - (s true).vonNeumann ∧ _
  constructor <;> linarith only [bound.1,bound.2]
