-- Prove2me | Theorems.hex_f3.hex_0c.Thm_GlobalTheory_IdealComapPreimage_main
-- name    : GlobalTheory.IdealComapPreimage.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:00:59.9069+00:00
-- url     : https://prove2.me/theorems/f30c1498-ba61-4bf9-a8be-9e2cc83c7728
-- title:
--   Ideal Comap Preimage: main
-- statement:
--   The Ideal Comap Preimage construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IdealEqComap.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IdealEqComap.lean#L28-L31

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IdealComapPreimage
open IsDedekindDomain

theorem GlobalTheory.IdealComapPreimage.main : ∀ {p : ℕ}, Nat.Prime p → ∀ {v v' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)}, (↑p : NumberField.RingOfIntegers ℚ) ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal v → (↑p : NumberField.RingOfIntegers ℚ) ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal v' → v = v' := by sorry
