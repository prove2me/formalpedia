-- Prove2me | Theorems.hex_f7.hex_8a.Thm_GlobalTheory_ArchUniq_SchrLip_pairL_apply
-- name    : GlobalTheory.ArchUniq.SchrLip.pairL_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:40.902078+00:00
-- url     : https://prove2.me/theorems/f78af3f0-fabd-569a-9159-0219f77e51d7
-- title:
--   Schr Lip: pair L apply
-- statement:
--   The Schr Lip construction uses the pair L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L181-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L181-L181

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_76.hex_e7.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_pairL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]

theorem GlobalTheory.ArchUniq.SchrLip.pairL_apply {P : V → V → ℝ} (hP : IsPairing P) (b y : V) : pairL hP b y = P y b := by sorry

attribute [defeq] GlobalTheory.ArchUniq.SchrLip.pairL_apply
