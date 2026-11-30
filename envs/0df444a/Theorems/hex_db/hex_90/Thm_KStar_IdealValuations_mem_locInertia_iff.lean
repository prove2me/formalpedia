-- Prove2me | Theorems.hex_db.hex_90.Thm_KStar_IdealValuations_mem_locInertia_iff
-- name    : KStar.IdealValuations.mem_locInertia_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:19.594823+00:00
-- url     : https://prove2.me/theorems/db90ac7c-fefd-537d-b562-04b932295270
-- title:
--   Ideal Valuations: mem loc Inertia iff
-- statement:
--   The Ideal Valuations construction uses the mem loc Inertia iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocRootsY.lean#L150-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocRootsY.lean#L150-L168

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
import Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]

theorem KStar.IdealValuations.mem_locInertia_iff (g : Gal(PadicAlgCl l/ℚ_[l])) :
    g ∈ locInertia l ↔ IsResTrivial l g := by sorry
