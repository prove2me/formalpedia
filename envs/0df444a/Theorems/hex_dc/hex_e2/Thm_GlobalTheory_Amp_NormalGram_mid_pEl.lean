-- Prove2me | Theorems.hex_dc.hex_e2.Thm_GlobalTheory_Amp_NormalGram_mid_pEl
-- name    : GlobalTheory.Amp.NormalGram.mid_pEl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:17:13.302127+00:00
-- url     : https://prove2.me/theorems/dce2e893-85f7-5799-a916-c1d0dbbbb490
-- title:
--   Normal Gram: mid p El
-- statement:
--   The Normal Gram construction uses the mid p El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramEqGramDetProjectionNormalForm.lean#L152-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramEqGramDetProjectionNormalForm.lean#L152-L172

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

theorem GlobalTheory.Amp.NormalGram.mid_pEl (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (v : Fin (2 * r + k + 1) → ℂ)
    (hv : ∀ a, v (esI k r a) = 0) : mid k r (pEl k r B S *ᵥ v) = mid k r v := by sorry
