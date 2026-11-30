-- Prove2me | Theorems.hex_f7.hex_d7.Thm_Kisage_protocol_delete_intent_is_prune
-- name    : Kisage.protocol_delete_intent_is_prune
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:21.5469+00:00
-- url     : https://prove2.me/theorems/f7d7b5e7-36c1-512a-81f7-de534c20f019
-- title:
--   Kisage: protocol delete intent is prune
-- statement:
--   Prune eligibility and Delete + Own authorization are inherited from the actual Plan,
--       before installing the active Pending Delete.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L548-L557
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L548-L557

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.protocol_delete_intent_is_prune {s s' : ProtocolState}
    {path : PathID} {actor : ActorID} {value : Value}
    (h : Step s (.intent (.delete path actor value)) s') :
    s.plannedMode = .prune ∧ ∃ inp, s.plannedInput = some inp ∧
      inp.declared = none ∧ PermSet.allows inp.granted permDeleteOwn = true := by sorry
