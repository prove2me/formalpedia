-- Prove2me | Theorems.hex_e8.hex_97.Thm_GlobalTheory_SiegelMoeb_sp_block_rel
-- name    : GlobalTheory.SiegelMoeb.sp_block_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:26.398848+00:00
-- url     : https://prove2.me/theorems/e89788bb-f761-5c9f-ba01-8c93d80e4862
-- title:
--   Siegel Moeb: sp block rel
-- statement:
--   The Siegel Moeb construction uses the sp block rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoebImaginaryPartTransform.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoebImaginaryPartTransform.lean#L9-L25

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.SiegelMoeb

theorem GlobalTheory.SiegelMoeb.sp_block_rel {g : ℕ} (γ : Sp g) :
    γ.mat.toBlocks₂₁ᵀ * γ.mat.toBlocks₁₁ = γ.mat.toBlocks₁₁ᵀ * γ.mat.toBlocks₂₁ ∧
    γ.mat.toBlocks₂₂ᵀ * γ.mat.toBlocks₁₂ = γ.mat.toBlocks₁₂ᵀ * γ.mat.toBlocks₂₂ ∧
    γ.mat.toBlocks₂₂ᵀ * γ.mat.toBlocks₁₁ - γ.mat.toBlocks₁₂ᵀ * γ.mat.toBlocks₂₁ = 1 ∧
    γ.mat.toBlocks₁₁ᵀ * γ.mat.toBlocks₂₂ - γ.mat.toBlocks₂₁ᵀ * γ.mat.toBlocks₁₂ = 1 := by sorry
