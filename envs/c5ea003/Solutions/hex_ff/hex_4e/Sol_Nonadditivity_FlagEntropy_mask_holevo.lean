-- Prove2me | solution 1 for Nonadditivity.FlagEntropy.mask_holevo
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:40:22.041286+00:00
-- url     : https://prove2.me/submissions/dea4443c-88f9-40d7-86ed-99b9c2f454ff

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
import Theorems.hex_84.hex_12.Thm_Nonadditivity_FlagEntropy_entropy_of_flags
import Theorems.hex_85.hex_c6.Thm_Nonadditivity_FlagEntropy_range_holevo
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Theorems.hex_b4.hex_15.Thm_Nonadditivity_MaskAction_maskChannel_block

/-! Entropy and Holevo bounds for the actual reported mask, including the
classical flag entropy, which cancels between signals and their average. -/

open Nonadditivity
open Nonadditivity.FlagEntropy
open Entropy Channels StateEnsembles
open scoped Matrix NNReal
variable {d F : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F]





variable {p m : ℕ} [NeZero p]

theorem solution [Nonempty d] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (R : ℝ)
    (h : ∀ ρ : DensityMatrix d, (∑ b, Tilt.maskMass r b * (Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) ≤ R) :
    (Flagged.maskChannel r hr0 hr1 U).holevo ≤ R := by
  let w := Tilt.maskMass (m := m) r
  have hw (b) : 0 ≤ w b := Finset.prod_nonneg fun i _ => by split <;> linarith
  have sum : ∑ b, w b = 1 := by simpa [w,Tilt.maskMass] using Tilt.supportSurvival r (∅ : Finset (Fin m))
  have entropy (ρ : DensityMatrix d) := entropy_of_flags w hw sum
    (fun b => (MaskAction.conditionalChannel b U).output ρ) ((Flagged.maskChannel r hr0 hr1 U).output ρ)
    (fun b => MaskAction.maskChannel_block r hr0 hr1 U b ρ.matrix) (by
      intro f g hfg i j
      simp only [KrausChannel.output_matrix, Flagged.maskChannel, Flagged.independentChannel,
        Flagged.channel_entry, if_neg hfg])
  let u := shannon w + Real.log (Fintype.card d)
  have k (A : ℝ) : ∑ b, w b * A = A := by rw [← Finset.sum_mul, sum, one_mul]
  have hh := range_holevo (Flagged.maskChannel r hr0 hr1 U) (u-R) u (fun ρ => by
    rw [entropy ρ]
    have lo := h ρ
    change (∑ b, w b * _) ≤ R at lo
    simp only [mul_sub, Finset.sum_sub_distrib, k] at lo
    have up := Finset.sum_le_sum (s := Finset.univ) (fun b _ => mul_le_mul_of_nonneg_left
      (((MaskAction.conditionalChannel b U).output ρ).vonNeumann_le_log_dim) (hw b))
    rw [k] at up
    dsimp [u]; constructor <;> linarith only [lo,up])
  linarith only [hh]
