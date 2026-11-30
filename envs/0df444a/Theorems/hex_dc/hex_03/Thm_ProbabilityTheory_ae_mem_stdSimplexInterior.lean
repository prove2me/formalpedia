-- Prove2me | Theorems.hex_dc.hex_03.Thm_ProbabilityTheory_ae_mem_stdSimplexInterior
-- name    : ProbabilityTheory.ae_mem_stdSimplexInterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:17:17.437806+00:00
-- url     : https://prove2.me/theorems/dc03a284-d796-4276-922d-38d9222cbc01
-- title:
--   Probability Theory: ae mem std Simplex Interior
-- statement:
--   Almost every point of the simplex is in its positive-coordinate interior.
--   For an empty index type the simplex measure is zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L56-L68
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L56-L68

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.ae_mem_stdSimplexInterior :
    ∀ᵐ u ∂MeasureTheory.Measure.stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι),
      u ∈ stdSimplexInterior := by sorry
