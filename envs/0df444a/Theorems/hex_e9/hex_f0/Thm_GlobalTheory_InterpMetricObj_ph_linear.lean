-- Prove2me | Theorems.hex_e9.hex_f0.Thm_GlobalTheory_InterpMetricObj_ph_linear
-- name    : GlobalTheory.InterpMetricObj.ph_linear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:05:28.412899+00:00
-- url     : https://prove2.me/theorems/e9f038d0-8cee-54f7-b035-02acfcb2eee1
-- title:
--   Interp Metric Obj: ph linear
-- statement:
--   The Interp Metric Obj construction uses the ph linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSizeAndRangeBound.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSizeAndRangeBound.lean#L20-L30

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_62.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundaryStatement
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBoundStatement
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowthStatement
import Definitions.hex_20.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmoothStatement
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialVanishesFarStatement
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialApproximationStatement
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.InterpMetricObj

theorem GlobalTheory.InterpMetricObj.ph_linear : OnObj fun _ O _ T _ _ => ∀ c σ x, x ∉ (T.M c).Z σ → IsLinearMap ℝ fun u => (T.F c).ph u σ x := by sorry
