-- Prove2me | Theorems.hex_ff.hex_38.Thm_GlobalTheory_BlockPoint_sum_range_two_mul_pairs
-- name    : GlobalTheory.BlockPoint.sum_range_two_mul_pairs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:30:05.086308+00:00
-- url     : https://prove2.me/theorems/ff3804ab-07f1-53d6-b8c5-01b7ea566034
-- title:
--   Block Point: sum range two mul pairs
-- statement:
--   The Block Point construction uses the sum range two mul pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithCalcSwapRegular.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithCalcSwapRegular.lean#L21-L28

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_46.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricSmoothStatement
import Definitions.hex_25.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricCurvatureStatement
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithCalcSwapRegular
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.BlockPoint
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.BlockPoint

theorem GlobalTheory.BlockPoint.sum_range_two_mul_pairs {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by sorry
