-- Prove2me | Theorems.hex_df.hex_4c.Thm_KStar_Ram_sum_rootWeight_eq_avgCondExp
-- name    : KStar.Ram.sum_rootWeight_eq_avgCondExp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:32:58.668362+00:00
-- url     : https://prove2.me/theorems/df4cc651-6583-5f84-92e5-dfd106bc4074
-- title:
--   Ram: sum root Weight eq avg Cond Exp
-- statement:
--   The Ram construction uses the sum root Weight eq avg Cond Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Filtration.lean#L236-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Filtration.lean#L236-L259

import Definitions.hex_aa.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_BridgeDefs
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_da.hex_cb.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Filtration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
open Classical

theorem KStar.Ram.sum_rootWeight_eq_avgCondExp (H : Subgroup (ZMod N)ˣ) :
    ∑ g ∈ Finset.univ.filter (fun g : (ZMod N)ˣ => g ∉ H),
        rootWeight l (addOrderOf ((g : ZMod N) - 1)) =
      avgCondExp l (annihilator ℂ (H : Set (ZMod N)ˣ)) := by sorry
