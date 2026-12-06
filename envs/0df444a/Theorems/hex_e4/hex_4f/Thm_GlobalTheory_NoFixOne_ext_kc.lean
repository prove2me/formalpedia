-- Prove2me | Theorems.hex_e4.hex_4f.Thm_GlobalTheory_NoFixOne_ext_kc
-- name    : GlobalTheory.NoFixOne.ext_kc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:56.274365+00:00
-- url     : https://prove2.me/theorems/e44fd7e0-ffb2-5575-b330-9c797cd0279f
-- title:
--   No Fix One: ext kc
-- statement:
--   The No Fix One construction uses the ext kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L67-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L67-L96

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.NoFixOne.ext_kc {P Q R S : ℕ} (c : ℂ) (f : Pol P Q R S)
    (h : ∀ Y : Mat P Q, IsKC Y → Y ∈ upq P Q → fockAct1 P Q R S Y f + (c * Y.trace) • f = 0)
    (Y : Mat P Q) (hY : IsKC Y) : fockAct1 P Q R S Y f + (c * Y.trace) • f = 0 := by sorry
