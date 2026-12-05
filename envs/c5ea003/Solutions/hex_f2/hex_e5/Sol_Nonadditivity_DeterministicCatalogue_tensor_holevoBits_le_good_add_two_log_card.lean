-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.tensor_holevoBits_le_good_add_two_log_card
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:07.964655+00:00
-- url     : https://prove2.me/submissions/fc045128-e97c-4bec-bea2-9fa9fd995b55

import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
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
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Theorems.hex_da.hex_b3.Thm_Nonadditivity_DeterministicCatalogue_holevo_le_marginal_add_two_log_card
import Theorems.hex_e3.hex_23.Thm_Nonadditivity_DeterministicCatalogue_partialTraceA_tensor_map

/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open scoped BigOperators



open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]









private theorem vendor_average {outputs : Set (DensityMatrix G)} (e : Ensemble outputs) :
    (Nonadditivity.DeterministicCatalogue.vendorToQIT e).averageState = FlagEntropy.toState e.average := by
  apply QIT.State.ext
  change (∑ i, (⟨e.weight i, e.weight_nonneg i⟩ : NNReal) • (e.state i).matrix) =
    ∑ i, (e.weight i : ℂ) • (e.state i).matrix
  rfl

private theorem vendor_information {outputs : Set (DensityMatrix G)} (e : Ensemble outputs) :
    (Nonadditivity.DeterministicCatalogue.vendorToQIT e).holevoInformation * Real.log 2 = e.information := by
  simp only [QIT.Ensemble.holevoInformation, vendor_average, sub_mul, Finset.sum_mul,
    FlagEntropy.toState_entropy, Ensemble.information]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change e.weight i * (FlagEntropy.toState (e.state i)).vonNeumann * Real.log 2 = _
  rw [mul_assoc, FlagEntropy.toState_entropy]

private def goodEnsemble (T : KrausChannel A E K) (S : KrausChannel B G H)
    (e : Ensemble (T.tensor S).outputs) : Ensemble S.outputs where
  size := e.size
  weight := e.weight
  weight_nonneg := e.weight_nonneg
  weight_sum := e.weight_sum
  state i := Nonadditivity.DeterministicCatalogue.vendorMarginal (e.state i)
  state_mem i := by
    obtain ⟨ρ, hρ⟩ := e.state_mem i
    refine ⟨Nonadditivity.DeterministicCatalogue.vendorMarginal ρ, ?_⟩
    rw [← hρ]
    apply DensityMatrix.ext
    exact (partialTraceA_tensor_map T S ρ.matrix).symm



open RegularizedHolevo



end Nonadditivity.DeterministicCatalogue

end

/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/


open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open scoped BigOperators



open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

theorem solution [Nonempty A] [Nonempty B] [Nonempty G]
    (T : KrausChannel A E K) (S : KrausChannel B G H) :
    (T.tensor S).holevoBits ≤ S.holevoBits + 2 * QIT.log2 (Fintype.card E) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [KrausChannel.holevoBits_def, KrausChannel.holevoBits_def, div_le_iff₀ hlog,
    add_mul, div_mul_cancel₀ _ hlog.ne']
  obtain ⟨ρ, hρ⟩ := (T.tensor S).outputs_nonempty
  change sSup (Set.range (fun e : Ensemble (T.tensor S).outputs => e.information)) ≤ _
  apply csSup_le
  · exact ⟨(StateEnsembles.singleton ρ hρ).information, StateEnsembles.singleton ρ hρ, rfl⟩
  rintro _ ⟨e, rfl⟩
  let g := goodEnsemble T S e
  have h := holevo_le_marginal_add_two_log_card (Nonadditivity.DeterministicCatalogue.vendorToQIT e)
  have hg : (Nonadditivity.DeterministicCatalogue.vendorToQIT e).marginalBipartiteB = Nonadditivity.DeterministicCatalogue.vendorToQIT g := rfl
  rw [hg] at h
  have h' := mul_le_mul_of_nonneg_right h hlog.le
  rw [vendor_information e, add_mul] at h'
  have hg' : g.information ≤ S.holevo :=
    le_csSup (information_bddAbove S.outputs) ⟨g, rfl⟩
  exact h'.trans (add_le_add ((vendor_information g).le.trans hg') le_rfl)
