-- Prove2me | Theorems.hex_e3.hex_13.Thm_MeasureTheory_lintegral_stdSimplex_split_at
-- name    : MeasureTheory.lintegral_stdSimplex_split_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:17:52.389473+00:00
-- url     : https://prove2.me/theorems/e313081d-dc87-42ad-b343-4e95e54ce2b2
-- title:
--   Measure Theory: lintegral std Simplex split at
-- statement:
--   Tonelli reduction of a nonnegative integral over the standard simplex after separating one
--   coordinate. Unlike `integral_stdSimplex_split_at`, no integrability hypothesis is required.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L534-L562
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L534-L562

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical

theorem MeasureTheory.lintegral_stdSimplex_split_at
    (i : ι) [Nontrivial ι] (f : (ι → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ u in Convexity.StdSimplex.coordinateSet ℝ ι, f u ∂stdSimplexMeasure =
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal ((1 - t) ^ (card ι - 2)) *
          ∫⁻ v in Convexity.StdSimplex.coordinateSet ℝ {j // j ≠ i},
            f (stdSimplexCoordMap i (fun j ↦ (1 - t) * v j)) ∂stdSimplexMeasure := by sorry
