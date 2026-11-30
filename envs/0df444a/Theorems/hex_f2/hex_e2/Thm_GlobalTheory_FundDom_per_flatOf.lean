-- Prove2me | Theorems.hex_f2.hex_e2.Thm_GlobalTheory_FundDom_per_flatOf
-- name    : GlobalTheory.FundDom.per_flatOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:35:43.957076+00:00
-- url     : https://prove2.me/theorems/f2e2067c-812d-473f-accc-a2a1f2932b61
-- title:
--   Fund Dom: per flat Of
-- statement:
--   The Fund Dom construction uses the per flat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusFundamentalDomainCovers.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusFundamentalDomainCovers.lean#L20-L39

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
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
open GlobalTheory GlobalTheory.FundDom

theorem GlobalTheory.FundDom.per_flatOf {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (hA : (A.map Complex.im).det ≠ 0)
    (z : Fin g → ℂ) : per A (flatOf A z) = z := by sorry
