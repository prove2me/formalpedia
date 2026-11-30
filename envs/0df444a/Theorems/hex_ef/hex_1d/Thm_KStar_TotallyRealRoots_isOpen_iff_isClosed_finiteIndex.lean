-- Prove2me | Theorems.hex_ef.hex_1d.Thm_KStar_TotallyRealRoots_isOpen_iff_isClosed_finiteIndex
-- name    : KStar.TotallyRealRoots.isOpen_iff_isClosed_finiteIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:11:07.693823+00:00
-- url     : https://prove2.me/theorems/ef1d9251-66cf-4d24-af2e-b73aba7820eb
-- title:
--   Totally Real Roots: is Open iff is Closed finite Index
-- statement:
--   The Totally Real Roots construction uses the is Open iff is Closed finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/PrincTop.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/PrincTop.lean#L48-L57

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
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

theorem KStar.TotallyRealRoots.isOpen_iff_isClosed_finiteIndex (U : Subgroup ℤ_[l]ˣ) :
    IsOpen (U : Set ℤ_[l]ˣ) ↔ IsClosed (U : Set ℤ_[l]ˣ) ∧ U.FiniteIndex := by sorry
