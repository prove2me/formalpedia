-- Prove2me | Theorems.hex_ef.hex_d7.Thm_GlobalTheory_ThetaTranslateLocal_iso_congr
-- name    : GlobalTheory.ThetaTranslateLocal.iso_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:39:28.726101+00:00
-- url     : https://prove2.me/theorems/efd78c77-c0fd-4230-a131-da466ad4e23a
-- title:
--   Theta Translate Local: iso congr
-- statement:
--   The Theta Translate Local construction uses the iso congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorTrivializationExists.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorTrivializationExists.lean#L51-L57

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.ThetaTranslateLocal.iso_congr {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j₁ j₂ j₁' j₂' : Fl g → Pt E g → ℂ} {φ : Pt E g → ℂ}
    (e : ∀ l ∈ M, ∀ P ∈ cov U g, j₁ l P = j₂ l P) (e' : ∀ l ∈ M, ∀ P ∈ cov U g, j₁' l P = j₂' l P)
    (h : IsBundleIso U τ M j₁ j₁' φ) : IsBundleIso U τ M j₂ j₂' φ := by sorry
