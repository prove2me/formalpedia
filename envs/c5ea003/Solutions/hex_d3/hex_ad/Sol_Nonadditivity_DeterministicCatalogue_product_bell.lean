-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.product_bell
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:58.808952+00:00
-- url     : https://prove2.me/submissions/f3addf0d-2d0e-4b99-9412-2f64c216e68c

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
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_88.hex_56.Thm_Nonadditivity_BellReadout_manuscript_readout_bound
import Theorems.hex_65.hex_2b.Thm_Nonadditivity_Channels_KrausChannel_holevo_tensor_superadditive
import Theorems.hex_ae.hex_87.Thm_Nonadditivity_DeterministicCatalogue_chi_tensor_shuffle
import Theorems.hex_fc.hex_91.Thm_Nonadditivity_Dilation_bell_output_law

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Scalar consequences of the nonadditivity construction

All logarithms in information quantities are base two. This module proves
the real-variable inequalities in the manuscript. The channel quantities
are explicit real arguments: their quantum interpretation and the unitary
existence assertion are not asserted by this module.
-/

noncomputable section

namespace Nonadditivity.Scalar





























end Nonadditivity.Scalar

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# The actual channel bounds in the manuscript's base-two convention

The underlying Holevo information is defined on finite ensembles of genuine
quantum output states.  Division by the positive constant `log 2` converts
the proved natural-logarithm results without changing any channel or model.
-/

noncomputable section

namespace Nonadditivity.Channels.KrausChannel

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]









end Nonadditivity.Channels.KrausChannel

namespace Nonadditivity.HolevoBits

open Entropy Channels Channels.KrausChannel AdjointPurity BlockConstruction Conversion Scalar
open scoped Matrix.Norms.L2Operator





variable {K : ℕ} [NeZero K]



end Nonadditivity.HolevoBits

end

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























theorem quantity_nonneg [Nonempty ι] {outputs : Set (DensityMatrix ι)}
    (hne : outputs.Nonempty) : 0 ≤ quantity outputs := by
  obtain ⟨ρ, hρ⟩ := hne
  have h := le_csSup (information_bddAbove outputs)
    (show (singleton ρ hρ).information ∈ Set.range (fun e : Ensemble outputs => e.information)
      from ⟨singleton ρ hρ, rfl⟩)
  simpa [quantity] using h









end Nonadditivity.StateEnsembles

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-! # Holevo information of concrete Kraus channels

The quantity below is defined by all finite ensembles of actual channel
outputs. The adjoint certificate theorem supplies its entropy hypotheses
from the Kraus formula, without assuming trace duality or positivity.
-/

noncomputable section

namespace Nonadditivity.Channels.KrausChannel

open Nonadditivity Entropy AdjointPurity
open scoped Matrix.Norms.L2Operator

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]









theorem holevo_nonneg [Nonempty ι] [Nonempty ο] (T : KrausChannel ι ο κ) :
    0 ≤ T.holevo := StateEnsembles.quantity_nonneg T.outputs_nonempty

theorem holevoBits_nonneg [Nonempty ι] [Nonempty ο] (T : KrausChannel ι ο κ) :
    0 ≤ T.holevoBits :=
  div_nonneg T.holevo_nonneg Scalar.log_two_pos.le









end Nonadditivity.Channels.KrausChannel

end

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



















end StateEnsembles

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]









theorem holevoBits_tensor_superadditive
    [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) :
    T.holevoBits + S.holevoBits ≤ (T.tensor S).holevoBits := by
  simpa only [holevoBits, add_div] using
    div_le_div_of_nonneg_right (T.holevo_tensor_superadditive S) Scalar.log_two_pos.le









end Channels.KrausChannel
end Nonadditivity

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Asymptotic separation for actual finite quantum channels

The channels in this file are actual finite Kraus CPTP maps. They are chosen
from the proved qualitative realization using the specified normalized Haar
matrix model. The two remaining analytic inputs are displayed explicitly:
Collins--Youn's free-operator bound and the canonical Haar strong convergence
statement. No numerical Holevo family or entropy inequality is assumed.

The quantities here are Holevo information in bits. The file makes no
operational-capacity assertion and requires no coding theorem.
-/

noncomputable section

namespace Nonadditivity.ActualConsequences

open Filter Topology
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped BigOperators Matrix ComplexOrder



attribute [instance] FiniteQuantumChannel.inputFinite FiniteQuantumChannel.inputDecidable
  FiniteQuantumChannel.inputNonempty FiniteQuantumChannel.outputFinite
  FiniteQuantumChannel.outputDecidable FiniteQuantumChannel.outputNonempty
  FiniteQuantumChannel.environmentFinite

namespace FiniteQuantumChannel















theorem chi_nonneg (T : FiniteQuantumChannel) : 0 ≤ T.chi := T.channel.holevoBits_nonneg



end FiniteQuantumChannel

































end Nonadditivity.ActualConsequences

end

/-! Joint Bell encoding for the mask and multiplier channels. Conditional on the
public mask and multipliers the Bell-label error is uniform on a product set. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h

















/-- Each public multiplier specifies a set of exactly \(h\) possible errors on
a retained coordinate. The displaced Bell ensemble achieves the associated
rate with an arbitrary orthogonal projective Weyl representation. -/
theorem bell_lower (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ)
    (hW : ∀ y, W y = (U y : Matrix d d ℂ)) (phase : G → G → ℂ)
    (mul : ∀ y z, W y * W z = phase y z • W (y + z))
    (unit : ∀ y z, Complex.normSq (phase y z) = 1) (adj : ∀ y, (W y)ᴴ = W (-y))
    (orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0)
    (e : (d × d) ≃ G) (hh : 0 < h) (hhp : h ≤ p)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    (m : ℝ) * l * Real.log ((p : ℝ) / h) ≤
      ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).holevo := by
  let S := Nonadditivity.Dilation.groupedPair l hl hl' hh U
  let f := (Equiv.refl (M × F)).prodCongr e
  have eq : (readoutChannel l hl hl' hh U e).holevo =
      ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).holevo :=
    (KrausChannel.holevo_reindex S (Equiv.refl _) f).trans (KrausChannel.holevo_reindex _ _ _)
  rw [← eq]
  exact BellReadout.manuscript_readout_bound _ (input W orth) (BellDecode.basis W orth e)
    l (prob F) (prob_sum _) (bellErrors hhp) hh (fun A i => by simp [bellErrors])
    (bell_output_law U W hW phase mul unit adj orth e hh hhp l hl hl')



end Nonadditivity.Dilation

end

/-! Physical input bases and the Bell rate for a nonsingular form of any
even size. The coordinate pairing fixes the displacement for each noise label. -/

noncomputable section
namespace Nonadditivity.Dilation
open CoreTensor Channels
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]
local notation "V" => Fin m → ZMod p
local notation "D" => Fin (p^(m/2))





variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (two : (2 : ZMod p) ≠ 0) (X : Representation B d)
  (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)



/-- A one-use Bell ensemble for the actual displacements associated with B. -/
theorem representation_bell (hh : 0 < Nat.sqrt p) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let U := (SprinklingChart.system B ha hn two X hd).U
    (m : ℝ)*l*Real.log ((p : ℝ)/Nat.sqrt p) ≤
      ((Flagged.maskChannel l lo hi U).tensor (partner hh U)).holevo := by
  let S := SprinklingChart.system B ha hn two X hd
  let W := fun y => (S.U y : Matrix d d ℂ)
  choose phase phase_unit mul using S.mul
  have adj (a : V) : (W a)ᴴ = W (-a) := by
    change (X.W (-DualMask.dual B hn a))ᴴ = X.W (-DualMask.dual B hn (-a))
    rw [← X.adjoint, map_neg]
  let e : (d × d) ≃ V := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  exact bell_lower S.U W (fun _ => rfl) phase mul phase_unit adj
    (displacement_orthogonal B ha hn X) e hh (Nat.sqrt_le_self p) l lo hi

end Nonadditivity.Dilation

end

/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational



variable {p : ℕ} [Fact p.Prime]

namespace WeylBlock
















theorem block_bell (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ)
    (lo : 0 ≤ l) (hi : l ≤ 1) :
    (a.size : ℝ) * (l * QIT.log2 ((p : ℝ) / Nat.sqrt p)) ≤
      (tensorChannel (a.mask two l lo hi) (a.dilation two)).chi := by
  change _ ≤ _ / Real.log 2
  apply (le_div_iff₀ (Real.log_pos one_lt_two)).2
  have h := Dilation.representation_bell a.bilinear (ChartCore.matrix_isAlt _ two)
    a.nondegenerate two (a.weyl two) (Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size, two_mul]⟩)
    (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) l lo hi
  exact le_trans (by simp [QIT.log2, mul_assoc, (Real.log_pos one_lt_two).ne']) h



end WeylBlock













end Nonadditivity.DeterministicCatalogue

end

/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational



variable {p : ℕ} [Fact p.Prime]

namespace Nonadditivity.DeterministicCatalogue.WeylBlock




















end Nonadditivity.DeterministicCatalogue.WeylBlock

theorem solution (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    ((xs.map WeylBlock.size).sum : ℝ) * (l * QIT.log2 ((p : ℝ) / Nat.sqrt p)) ≤
      (tensorChannel (maskProduct xs two l lo hi) (dilationProduct xs two)).chi := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul]
    exact FiniteQuantumChannel.chi_nonneg _
  | cons x xs ih =>
    let A := x.mask two l lo hi
    let B := maskProduct xs two l lo hi
    let C := x.dilation two
    let D := dilationProduct xs two
    change _ ≤ (tensorChannel (tensorChannel A B) (tensorChannel C D)).chi
    rw [chi_tensor_shuffle A B C D]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact (add_le_add (x.block_bell two l lo hi) ih).trans
      ((A.channel.tensor C.channel).holevoBits_tensor_superadditive (B.channel.tensor D.channel))
