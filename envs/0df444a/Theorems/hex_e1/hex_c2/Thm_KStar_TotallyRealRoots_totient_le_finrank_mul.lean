-- Prove2me | Theorems.hex_e1.hex_c2.Thm_KStar_TotallyRealRoots_totient_le_finrank_mul
-- name    : KStar.TotallyRealRoots.totient_le_finrank_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:51.813801+00:00
-- url     : https://prove2.me/theorems/e1c2c6c6-f947-592a-941c-336a413e30dd
-- title:
--   Totally Real Roots: totient le finrank mul
-- statement:
--   The Totally Real Roots construction uses the totient le finrank mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalOpen.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalOpen.lean#L19-L32

import Definitions.hex_8a.hex_bd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDegree
import Definitions.hex_b1.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E]

theorem KStar.TotallyRealRoots.totient_le_finrank_mul [NumberField E] (n : ℕ) :
    (l ^ n).totient ≤ Module.finrank ℚ E * Module.finrank E (adjoinRoots E (l ^ n)) := by sorry
