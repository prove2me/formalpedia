-- Prove2me | solution 1 for Nonadditivity.CatalogueBridge.flatNoiseBudget
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:29.766995+00:00
-- url     : https://prove2.me/submissions/58937771-9bc2-4ec4-8b00-86e58dc69fa7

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
import Definitions.hex_9c.hex_d5.Def_CapacityGap_OneShotPhysicalCode
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Definitions.hex_ad.hex_4d.Def_CapacityGap_SMFiniteShiftRight
import Definitions.hex_49.hex_d6.Def_CapacityGap_SMFiniteShiftSupport
import Definitions.hex_7c.hex_21.Def_CapacityGap_SMFiniteTiltBoundary
import Definitions.hex_b4.hex_7f.Def_CapacityGap_SMFiniteTiltFixed
import Definitions.hex_1b.hex_07.Def_CapacityGap_SMFiniteTiltPolynomial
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
import Mathlib.Data.Matrix.Mul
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
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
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
import Theorems.hex_e3.hex_15.Thm_Nonadditivity_OneShotParameters_wide_parameters
import Theorems.hex_84.hex_06.Thm_Nonadditivity_CatalogueSubmission_flagged_noise_support_error

namespace Nonadditivity.SMFiniteCompletion
end Nonadditivity.SMFiniteCompletion

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-! Rate and collision estimates for the linear Bell code in Corollary 2.
All communication rates in the statements use bits. -/
noncomputable section
namespace Nonadditivity.OneShotParameters



private theorem log2_pos {p : ℕ} (hp : 2 ≤ p) : 0 < QIT.log2 p := by
  have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_pos (Real.log_pos h) (Real.log_pos one_lt_two)

/-- Rounding down loses at most the number of bits in one field symbol. -/
theorem dimension_rate (p m : ℕ) (hp : 2 ≤ p) (l W g : ℝ) :
    (m:ℝ)*(l*W-g/2)-QIT.log2 p ≤ (dimension p m l W g : ℝ)*QIT.log2 p := by
  have lower := Nat.lt_floor_add_one ((m:ℝ)*(l*W-g/2)/QIT.log2 p)
  change _ < (dimension p m l W g : ℝ) + 1 at lower
  have h := (div_lt_iff₀ (log2_pos hp)).mp lower
  linarith



end Nonadditivity.OneShotParameters

end

open Nonadditivity
open Dilation DeterministicCatalogue OneShot

theorem solution {p m : ℕ} [Fact p.Prime] (q : QualitativeParameters.Bounds p)
    (big : 336 ≤ Real.log (p:ℝ)) (C : ℝ)
    (sep : C + (m:ℝ)*(1/(p:ℝ)) ≤ (m:ℝ)*(q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p)))
    (round : QIT.log2 p ≤ (m:ℝ)/(4*(p:ℝ))) :
    let g := 1/(2*(p:ℝ))
    let W := QIT.log2 ((p:ℝ)/Nat.sqrt p)
    ∃ j : ℕ, ∃ S : BellFlags p m → Finset (Word p m),
      ∃ w : BellFlags p m → Word p m → ℝ,
      C + (m:ℝ)/(2*(p:ℝ)) ≤ QIT.log2 (Fintype.card (Fin j → ZMod p)) ∧
      (∀ f z, 0 ≤ w f z) ∧ (∀ f z, z ∉ S f → w f z = 0) ∧
      (∀ a f z, readoutLaw (Nat.sqrt_le_self p) q.l a (f,a+z) = w f z) ∧
      (∑ f, (∑ z, w f z) * min 1 ((((p^j-1:ℕ):ℝ)*(S f).card)/(p:ℝ)^m)) ≤
        Real.exp (-(m:ℝ)*g^2/(8*W^2))+(2:ℝ)^(-(m:ℝ)*g/4) := by
  intro g W
  let j := OneShotParameters.dimension p m q.l W g
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have params := OneShotParameters.wide_parameters q big
  refine ⟨j, Nonadditivity.OneShot.compatible, Nonadditivity.OneShot.mass q.l, ?_, ?_, ?_, ?_, ?_⟩
  · have rate := OneShotParameters.dimension_rate p m (Fact.out : p.Prime).two_le q.l W g
    change (m:ℝ)*(q.l*W-g/2)-QIT.log2 p ≤ (j:ℝ)*QIT.log2 p at rate
    have bits : QIT.log2 (Fintype.card (Fin j → ZMod p)) = (j:ℝ)*QIT.log2 p := by
      simp [QIT.log2, Real.log_pow]; ring
    rw [bits]
    change C + (m:ℝ)*(1/(p:ℝ)) ≤ (m:ℝ)*(q.l*W) at sep
    dsimp only [g] at rate
    simp only [div_eq_mul_inv,mul_inv_rev] at rate round sep ⊢
    linarith only [rate,round,sep]
  · intro f z
    have hb : 0 ≤ BellReadout.maskMass q.l f.1 :=
      Finset.prod_nonneg (fun i _ => by split <;> linarith [q.retention_lo,q.retention_hi])
    have ha : 0 ≤ SubsetCapacity.prob _ f.2 := by unfold SubsetCapacity.prob; positivity
    unfold Nonadditivity.OneShot.mass Bell.uniformOn
    split <;> positivity
  · intro f z hz
    simp [Nonadditivity.OneShot.mass,Bell.uniformOn,hz]
  · intro a f z
    simp [Nonadditivity.OneShot.mass,Nonadditivity.OneShot.compatible,readoutLaw]
  · exact Nonadditivity.CatalogueSubmission.flagged_noise_support_error
      (p:=p) (m:=m) q.l g (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) (by dsimp [g]; positivity) params.1 params.2
      (bellErrors (Nat.sqrt_le_self p)) (fun _ _ => by simp [bellErrors])
      (Nonadditivity.OneShot.mass q.l) (fun b A => Nonadditivity.OneShot.sum_mass q.l (b,A))
