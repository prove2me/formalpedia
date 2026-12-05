-- Prove2me | solution 1 for Nonadditivity.CatalogueBridge.flatEntropy
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:17.828074+00:00
-- url     : https://prove2.me/submissions/4eb9b73b-c8cf-4367-9b72-8ff6ce2572ee

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_c1.hex_73.Def_CapacityGap_CatalogueCurrentFrame
import Definitions.hex_22.hex_fc.Def_CapacityGap_CatalogueCurrentSites
import Definitions.hex_a9.hex_ac.Def_CapacityGap_CatalogueSharpInputPenalty
import Definitions.hex_6b.hex_e8.Def_CapacityGap_CatalogueWideIrregular
import Definitions.hex_af.hex_e7.Def_CapacityGap_CatalogueWideRows
import Definitions.hex_36.hex_b4.Def_CapacityGap_DeterministicCatalogueMask
import Definitions.hex_de.hex_eb.Def_CapacityGap_DeterministicChannelsDilationRate
import Definitions.hex_c9.hex_18.Def_CapacityGap_DeterministicChannelsForm
import Definitions.hex_5c.hex_68.Def_CapacityGap_DeterministicEntropyGap
import Definitions.hex_98.hex_19.Def_CapacityGap_DeterministicReadout
import Definitions.hex_e1.hex_da.Def_CapacityGap_OneShotParameters
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Definitions.hex_ad.hex_4d.Def_CapacityGap_SMFiniteShiftRight
import Definitions.hex_49.hex_d6.Def_CapacityGap_SMFiniteShiftSupport
import Definitions.hex_7c.hex_21.Def_CapacityGap_SMFiniteTiltBoundary
import Definitions.hex_b4.hex_7f.Def_CapacityGap_SMFiniteTiltFixed
import Definitions.hex_1b.hex_07.Def_CapacityGap_SMFiniteTiltPolynomial
import Definitions.hex_e5.hex_3b.Def_Nonadditivity_TensorPowers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Theorems.hex_8c.hex_11.Thm_Nonadditivity_NonadditiveEntropy_Covariant_holevo_add_minimum
import Theorems.hex_02.hex_3b.Thm_Nonadditivity_NonadditiveEntropy_flagged_covariant

namespace Nonadditivity.SMFiniteCompletion
end Nonadditivity.SMFiniteCompletion

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/



/-!
# Finite tensor blocks of genuine density matrices and channels

The Hilbert-space indices are nested products. Block states and channels
are defined recursively using their actual Kronecker products, and the
entropy identities are proved by induction from the concrete binary law.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section

universe u







universe v

















end

end Nonadditivity.Entropy

namespace Nonadditivity.Channels.KrausChannel

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section



/-- Entropy of a product-input block's actual output is the sum of output entropies. -/
theorem tensor_output_entropy {ι μ ο ν κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [DecidableEq ο] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [Fintype η]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (ρ : DensityMatrix ι) (σ : DensityMatrix μ) :
    ((T.tensor S).output (ρ.tensor σ)).vonNeumann =
      (T.output ρ).vonNeumann + (S.output σ).vonNeumann := by
  rw [tensor_output, DensityMatrix.tensor_entropy]

universe u v w













end

end Nonadditivity.Channels.KrausChannel

/-! Equality of the one-use Holevo and minimum-output-entropy gaps for the
Nonadditive pair itself, including both of its classical output records. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Channels Entropy
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e o v G H F k s : Type*} [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype o] [DecidableEq o] [Fintype v] [DecidableEq v]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype F] [DecidableEq F] [Fintype k] [Fintype s]



omit [Fintype G] in
theorem CommutesUpToPhase.conjugate {B : ErrorBasis d G} (comm : CommutesUpToPhase B) :
    CommutesUpToPhase B.conjugate := by
  intro x a
  obtain ⟨c, hc, eq⟩ := comm x a
  refine ⟨conj c, (Complex.normSq_conj c).trans hc, ?_⟩
  ext i j : 1
  have h := congrArg (starRingEnd ℂ) (congrFun (congrFun eq i) j)
  simpa [ErrorBasis.conjugate, BellOutput.conjugateUnitary, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.map_apply, map_sum, smul_eq_mul] using h







omit [Fintype G] [Fintype H] in
theorem Covariant.tensor {T : KrausChannel d o k} {S : KrausChannel e v s}
    {B : ErrorBasis d G} {C : ErrorBasis e H} {V W}
    (covT : Covariant T B V) (covS : Covariant S C W) :
    Covariant (T.tensor S) (B.tensor C)
      (fun a => BellTensor.tensorUnitary (V a.1) (W a.2)) := by
  rintro ⟨a,b⟩ ⟨i,j⟩
  obtain ⟨c, hc, hx⟩ := covT a i
  obtain ⟨f, hf, hy⟩ := covS b j
  refine ⟨c * f, by simp [Complex.normSq_mul, hc, hf], ?_⟩
  change (T.kraus i ⊗ₖ S.kraus j) * ((B.U a : Matrix d d ℂ) ⊗ₖ (C.U b : Matrix e e ℂ)) =
    (c*f) • (((V a : Matrix o o ℂ) ⊗ₖ (W b : Matrix v v ℂ)) * (T.kraus i ⊗ₖ S.kraus j))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hx, hy, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]

private theorem mixed_tensor [Nonempty d] [Nonempty e] :
    (maximallyMixed d).tensor (maximallyMixed e) = maximallyMixed (d × e) := by
  apply DensityMatrix.ext
  simp [DensityMatrix.tensor, maximallyMixed, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, Fintype.card_prod, div_eq_inv_mul, mul_comm]



theorem minimumEntropy_gap [Nonempty d] [Nonempty e] [Nonempty G] [Nonempty H]
    [Nonempty o] [Nonempty v]
    {T : KrausChannel d o k} {S : KrausChannel e v s}
    {B : ErrorBasis d G} {C : ErrorBasis e H} {V W}
    (covT : Covariant T B V) (covS : Covariant S C W) :
    (T.tensor S).holevoBits - T.holevoBits - S.holevoBits =
      minimumEntropyBits T + minimumEntropyBits S - minimumEntropyBits (T.tensor S) := by
  have joint := (covT.tensor covS).holevo_add_minimum
  rw [← mixed_tensor, Channels.KrausChannel.tensor_output_entropy] at joint
  have gap : (T.tensor S).holevo - T.holevo - S.holevo =
      T.minimumEntropy + S.minimumEntropy - (T.tensor S).minimumEntropy := by
    linarith only [joint, covT.holevo_add_minimum, covS.holevo_add_minimum]
  simpa only [Channels.KrausChannel.holevoBits, minimumEntropyBits, sub_div, add_div] using
    congrArg (· / Real.log 2) gap

variable {p g h : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)







end Nonadditivity.NonadditiveEntropy

end



open Nonadditivity
open NonadditiveEntropy CoreTensor Channels
open scoped Matrix ComplexConjugate
variable {p m h : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "V" => Fin m → ZMod p

theorem solution (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (two : (2 : ZMod p) ≠ 0)
    (X : Nonadditivity.CoreTensor.Representation B d)
    (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)
    (hh : 0 < h) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let U := DualMask.displacement B ha hn X
    let P := Flagged.maskChannel l lo hi U
    let Q := Dilation.partner hh U
    (P.tensor Q).holevoBits - P.holevoBits - Q.holevoBits =
      (P.minimumEntropy + Q.minimumEntropy - (P.tensor Q).minimumEntropy) / Real.log 2 := by
  intro U P Q
  let basis : ErrorBasis d V :=
    ⟨U,Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm),Dilation.displacement_orthogonal B ha hn X⟩
  have comm : CommutesUpToPhase basis := by
    intro x y
    let sys := SprinklingChart.system B ha hn two X hd
    obtain ⟨c,hc,hxy⟩ := sys.mul x y
    obtain ⟨f,hf,hyx⟩ := sys.mul y x
    refine ⟨c * conj f, by simp [Complex.normSq_mul,hc,hf], ?_⟩
    let u (i : V) : Matrix d d ℂ := U i
    change u x * u y = (c * conj f) • (u y * u x)
    change u x * u y = c • u (x+y) at hxy
    change u y * u x = f • u (y+x) at hyx
    have cancel : conj f * f = 1 := by rw [mul_comm, Complex.mul_conj, hf]; norm_num
    rw [hxy,hyx,add_comm y x,smul_smul,mul_assoc,cancel,mul_one]
  have mask : Covariant P basis (flaggedAction (Fin m → Bool) basis) :=
    by apply flagged_covariant basis comm
  have dil : Covariant Q basis.conjugate (flaggedAction (Fin m → (ZMod p)ˣ) basis.conjugate) :=
    by apply flagged_covariant basis.conjugate comm.conjugate
  simpa only [minimumEntropyBits,sub_div,add_div] using minimumEntropy_gap mask dil
