-- Prove2me | Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CurvInterp_norm_deriv_le_of_punctured
-- name    : GlobalTheory.CurvInterp.norm_deriv_le_of_punctured
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:22:05.89441+00:00
-- url     : https://prove2.me/theorems/eaddc7c0-98b9-545d-b3ed-2116134d29d3
-- title:
--   Curv Interp: norm deriv le of punctured
-- statement:
--   The Curv Interp construction uses the norm deriv le of punctured property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricBoundPuncturedPolydisc.lean#L23-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricBoundPuncturedPolydisc.lean#L23-L75

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricPuncturedPolydiscBounds
import Definitions.hex_49.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydisc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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

theorem GlobalTheory.CurvInterp.norm_deriv_le_of_punctured {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (ball 0 δ)) (hne : ∀ ζ ∈ ball (0 : ℂ) δ, f ζ ≠ 0)
    (h1 : ∀ ζ ∈ ball (0 : ℂ) δ, ‖f ζ‖ < 1) :
    ‖deriv f 0‖ ≤ 4 * (-Real.log ‖f 0‖) * ‖f 0‖ / δ := by sorry
