-- Prove2me | Theorems.hex_dc.hex_9b.Thm_GlobalTheory_Amp_NormalGram_gramProj_mul
-- name    : GlobalTheory.Amp.NormalGram.gramProj_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:17:16.441612+00:00
-- url     : https://prove2.me/theorems/dc9b156e-5414-52ca-a26d-8e116201c26d
-- title:
--   Normal Gram: gram Proj mul
-- statement:
--   The Normal Gram construction uses the gram Proj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramEqGramDetProjectionNormalForm.lean#L182-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramEqGramDetProjectionNormalForm.lean#L182-L195

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_7e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismPropertiesStatement
import Definitions.hex_50.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructureStatement
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramEqGramDetProjectionNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalGram
variable {k r : ℕ}

theorem GlobalTheory.Amp.NormalGram.gramProj_mul {n j : ℕ} (P : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (C : Matrix (Fin j) (Fin j) ℂ)
    (w : Fin j → Fin n → ℂ) : gramProj P (fun a => ∑ b, C b a • w b) = ‖C.det‖ * gramProj P w := by sorry
