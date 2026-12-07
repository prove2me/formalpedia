-- Prove2me | Theorems.hex_e2.hex_4b.Thm_GlobalTheory_ArchUniq_SchrLip_translate_sub_le
-- name    : GlobalTheory.ArchUniq.SchrLip.translate_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:22:49.112898+00:00
-- url     : https://prove2.me/theorems/e24b41f0-4fff-51b6-98b0-6205904cbfb4
-- title:
--   Schr Lip: translate sub le
-- statement:
--   The Schr Lip construction uses the translate sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L39-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L39-L78

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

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

theorem GlobalTheory.ArchUniq.SchrLip.translate_sub_le (h : 𝓢(V, ℂ)) (c : V) (k m : ℕ) (y : V) :
    (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ m (fun x => h (x + c) - h x) y‖ ≤
      2 ^ k * (1 + ‖c‖) ^ k * ‖c‖ *
        (Finset.Iic (k, m + 1)).sup (fun p : ℕ × ℕ => SchwartzMap.seminorm ℂ p.1 p.2) h := by sorry
