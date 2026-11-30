-- Prove2me | Theorems.hex_e7.hex_04.Thm_ProbabilityTheory_sum_simplexNormalize_smul
-- name    : ProbabilityTheory.sum_simplexNormalize_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:38:19.99861+00:00
-- url     : https://prove2.me/theorems/e7043cdf-10c7-4b38-8afc-0a323a583fda
-- title:
--   Probability Theory: sum simplex Normalize smul
-- statement:
--   Radial coordinates recover a simplex point and its positive scale.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L130-L139
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L130-L139

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.sum_simplexNormalize_smul {t : ℝ} (ht : 0 < t) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    (∑ i, (t • u) i, simplexNormalize (t • u)) = (t, u) := by sorry
