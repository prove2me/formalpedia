-- Prove2me | Theorems.hex_75.hex_2c.Thm_ReweightedNPMLE_exists_half_sphere_net
-- name    : ReweightedNPMLE.exists_half_sphere_net
-- status  : Proved
-- author  : @Hansheng Jiang
-- created : 2026-11-26T03:45:37.357102+00:00
-- url     : https://prove2.me/theorems/752c4828-029f-46f4-adf6-5874fad7688c
-- title:
--   Existence of a small internal half-net of the unit sphere
-- statement:
--   Let $E$ be a nontrivial finite-dimensional real inner-product space of dimension $d$, with its Borel measurable structure. There exists a finite set $N$ of unit vectors such that $$|N|\le5^d,\qquad\forall u\ (\|u\|=1\Rightarrow\exists v\in N:\|u-v\|\le1/2).$$ Thus the unit sphere has an internal half-net with explicit dimension-dependent size.
-- source:
--   https://github.com/hanshengjiang/reweighted-npmle-lean/blob/5af8d16822c5a8a3f032b13eb95daea40f307484/ReweightedNPMLE/GammaProjection.lean#L413-L462

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.Order.Compact
import Definitions.hex_fb.hex_38.Def_ReweightedNPMLE_DirichletIndependence
import Definitions.hex_1d.hex_98.Def_ReweightedNPMLE_FiniteOptimizerFiber
import Definitions.hex_96.hex_fb.Def_ReweightedNPMLE_Weights

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

open ReweightedNPMLE

















/-! ### A Euclidean half-net with the paper's `5 ^ r` cardinality bound -/

theorem ReweightedNPMLE.exists_half_sphere_net
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ N : Finset E,
      N.card ≤ 5 ^ Module.finrank ℝ E ∧
      (∀ v ∈ N, ‖v‖ = 1) ∧
      ∀ u : E, ‖u‖ = 1 → ∃ v ∈ N, dist u v ≤ (1 / 2 : ℝ) := by sorry
