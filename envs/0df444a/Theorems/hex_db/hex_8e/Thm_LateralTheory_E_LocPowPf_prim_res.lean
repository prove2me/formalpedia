-- Prove2me | Theorems.hex_db.hex_8e.Thm_LateralTheory_E_LocPowPf_prim_res
-- name    : LateralTheory.E.LocPowPf.prim_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:52.049921+00:00
-- url     : https://prove2.me/theorems/db8ec151-3705-5404-9c24-2472c64a7aac
-- title:
--   Loc Pow Pf: prim res
-- statement:
--   The Loc Pow Pf construction uses the prim res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocPowPf.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocPowPf.lean#L14-L22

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

theorem LateralTheory.E.LocPowPf.prim_res {q : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (ξ : GlobalTheory.EtC.Prim q A) :
    IsPrimitiveRoot (residue A ξ.1) q := by sorry
