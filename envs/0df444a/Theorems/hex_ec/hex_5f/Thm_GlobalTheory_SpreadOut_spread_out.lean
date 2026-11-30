-- Prove2me | Theorems.hex_ec.hex_5f.Thm_GlobalTheory_SpreadOut_spread_out
-- name    : GlobalTheory.SpreadOut.spread_out
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:18.975979+00:00
-- url     : https://prove2.me/theorems/ec5f2f79-ec54-413e-a96c-8cd19ec5fa76
-- title:
--   Spread Out: spread out
-- statement:
--   The Spread Out construction uses the spread out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L41-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L41-L137

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumDen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.SpreadOut

theorem GlobalTheory.SpreadOut.spread_out : ∀ (T A : Type) [CommRing T] [CommRing A] [Algebra T A]
    [Algebra.FinitePresentation T A] (p : Ideal T) [p.IsPrime]
    (φ : A →ₐ[T] Localization.AtPrime p), ∃ f : T, f ∉ p ∧
      ∃ (s : A →ₐ[T] Localization.Away f) (ι : Localization.Away f →ₐ[T] Localization.AtPrime p),
        ι.comp s = φ := by sorry
