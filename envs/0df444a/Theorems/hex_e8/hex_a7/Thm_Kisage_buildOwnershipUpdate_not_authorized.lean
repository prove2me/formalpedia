-- Prove2me | Theorems.hex_e8.hex_a7.Thm_Kisage_buildOwnershipUpdate_not_authorized
-- name    : Kisage.buildOwnershipUpdate_not_authorized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:41:08.09991+00:00
-- url     : https://prove2.me/theorems/e8a77752-ac70-4ad8-83fa-d13ab9bdf653
-- title:
--   Kisage: build Ownership Update not authorized
-- statement:
--   Helper lemma: when `dec ≠ .authorized`, `buildOwnershipUpdate` is `none`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L30-L35
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L30-L35

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.buildOwnershipUpdate_not_authorized
    (path : PathID) (actor : ActorID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotAuth : dec ≠ .authorized) :
    buildOwnershipUpdate path actor dec act declared virtualOwner obs = none := by sorry
