-- Prove2me | solution 1 for Nonadditivity.FlagEntropy.range_holevo
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:36.761856+00:00
-- url     : https://prove2.me/submissions/4b72b9af-161f-4854-a203-ea1f29955461

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Definitions.hex_3f.hex_7c.Def_CapacityGap_QITState
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Definitions.hex_01.hex_31.Def_QIT_Information_Entropy_EntropyTensorPower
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
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Entropy and Holevo bounds for the actual reported mask, including the
classical flag entropy, which cancels between signals and their average. -/

open Nonadditivity
open Nonadditivity.FlagEntropy
open Entropy Channels StateEnsembles
open scoped Matrix NNReal
variable {d F : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F]

theorem solution {a c k : Type*} [Fintype a] [Nonempty a] [DecidableEq a]
    [Fintype c] [DecidableEq c] [Fintype k] (T : KrausChannel a c k) (l u : ℝ)
    (bound : ∀ ρ, l ≤ (T.output ρ).vonNeumann ∧ (T.output ρ).vonNeumann ≤ u) : T.holevo ≤ u-l := by
  obtain ⟨s, hs⟩ := T.outputs_nonempty
  have nonempty : (Set.range fun e : Ensemble T.outputs => e.information).Nonempty :=
    ⟨_, singleton s hs, rfl⟩
  apply csSup_le nonempty
  rintro _ ⟨e, rfl⟩
  have pre (i : Fin e.size) : ∃ a, T.output a = e.state i := e.state_mem i
  choose input hi using pre
  let τ := DensityMatrix.mixture e.weight e.weight_nonneg e.weight_sum input
  have eq : (T.output τ).matrix = e.average.matrix := by
    change T.linearMap (∑ i, (e.weight i : ℂ) • (input i).matrix) = ∑ i, (e.weight i : ℂ) • (e.state i).matrix
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg ((e.weight i : ℂ) • ·) (congrArg DensityMatrix.matrix (hi i))
  have upper := (bound τ).2
  rw [DensityMatrix.ext eq] at upper
  have lower : l ≤ ∑ i, e.weight i * (e.state i).vonNeumann := calc
    l = ∑ i, e.weight i * l := by rw [← Finset.sum_mul, e.weight_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hi i) ▸ (bound (input i)).1) (e.weight_nonneg i)
  exact sub_le_sub upper lower
