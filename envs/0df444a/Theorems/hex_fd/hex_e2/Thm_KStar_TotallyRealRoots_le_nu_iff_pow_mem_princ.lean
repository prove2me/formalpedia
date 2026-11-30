-- Prove2me | Theorems.hex_fd.hex_e2.Thm_KStar_TotallyRealRoots_le_nu_iff_pow_mem_princ
-- name    : KStar.TotallyRealRoots.le_nu_iff_pow_mem_princ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:03:13.295797+00:00
-- url     : https://prove2.me/theorems/fde27683-9b9f-452e-89b6-4044c23585b3
-- title:
--   Totally Real Roots: le nu iff pow mem princ
-- statement:
--   The Totally Real Roots construction uses the le nu iff pow mem princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/LeNuIffPowMemPrinc.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/LeNuIffPowMemPrinc.lean#L59-L62

import Definitions.hex_6e.hex_5c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots
import Definitions.hex_56.hex_65.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LeNuIffPowMemPrinc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable (l : ℕ) [Fact l.Prime]
variable {l}

theorem KStar.TotallyRealRoots.le_nu_iff_pow_mem_princ {U : Subgroup ℤ_[l]ˣ} {tr n : ℕ} :
    (n : ℕ∞) ≤ nu l U tr ↔ ∀ u ∈ U, u ^ tr ∈ princ l n := by sorry
