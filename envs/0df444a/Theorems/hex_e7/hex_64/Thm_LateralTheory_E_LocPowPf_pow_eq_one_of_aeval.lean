-- Prove2me | Theorems.hex_e7.hex_64.Thm_LateralTheory_E_LocPowPf_pow_eq_one_of_aeval
-- name    : LateralTheory.E.LocPowPf.pow_eq_one_of_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:40.101704+00:00
-- url     : https://prove2.me/theorems/e764964a-0aad-564e-9ca1-1574ce3628be
-- title:
--   Loc Pow Pf: pow eq one of aeval
-- statement:
--   The Loc Pow Pf construction uses the pow eq one of aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocPowPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocPowPf.lean#L8-L12

import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Definitions.hex_10.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LocPowPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.LocPowPf

theorem LateralTheory.E.LocPowPf.pow_eq_one_of_aeval {q : ℕ} {A : Type} [CommRing A] (ξ : A) (h : aeval ξ (cyclotomic q ℤ) = 0) : ξ ^ q = 1 := by sorry
