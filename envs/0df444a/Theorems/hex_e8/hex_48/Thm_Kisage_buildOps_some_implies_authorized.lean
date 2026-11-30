-- Prove2me | Theorems.hex_e8.hex_48.Thm_Kisage_buildOps_some_implies_authorized
-- name    : Kisage.buildOps_some_implies_authorized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:01:13.306959+00:00
-- url     : https://prove2.me/theorems/e84849e5-e985-40bc-a491-b5db8fb4d845
-- title:
--   Kisage: build Ops some implies authorized
-- statement:
--   Helper lemma: if any of `buildEnvOp`, `buildMetadataCandidate`, or `buildOwnershipUpdate` is `isSome`, `dec = .authorized`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L38-L45
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L38-L45

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.buildOps_some_implies_authorized
    (path : PathID) (actor : ActorID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hSome : (buildEnvOp path dec act declared virtualOwner obs).isSome = true ∨
             (buildMetadataCandidate path dec act declared virtualOwner obs).isSome = true ∨
             (buildOwnershipUpdate path actor dec act declared virtualOwner obs).isSome = true) :
    dec = .authorized := by sorry
