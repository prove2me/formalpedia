-- Prove2me | Theorems.hex_f5.hex_39.Thm_GlobalTheory_CurvInterp_modelGram_term_le
-- name    : GlobalTheory.CurvInterp.modelGram_term_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:20.340996+00:00
-- url     : https://prove2.me/theorems/f539396a-56d6-5686-bce7-32eac052d4b6
-- title:
--   Curv Interp: model Gram term le
-- statement:
--   The Curv Interp construction uses the model Gram term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricBoundPuncturedPolydisc.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricBoundPuncturedPolydisc.lean#L81-L90

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricPuncturedPolydiscBounds
import Definitions.hex_49.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydisc
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Complex Metric Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp

theorem GlobalTheory.CurvInterp.modelGram_term_le {e m : ℕ} (σ : Fin m → Option (Fin e)) (z w : Fin e → ℂ) (j : Fin e) :
    (modelGram σ z j j).re * ‖w j‖ ^ 2 ≤ gnorm (modelGram σ z) w ^ 2 := by sorry
