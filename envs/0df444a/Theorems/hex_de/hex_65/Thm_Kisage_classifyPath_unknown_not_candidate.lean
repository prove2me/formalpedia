-- Prove2me | Theorems.hex_de.hex_65.Thm_Kisage_classifyPath_unknown_not_candidate
-- name    : Kisage.classifyPath_unknown_not_candidate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:20:32.02732+00:00
-- url     : https://prove2.me/theorems/de655f2b-30bd-431f-8aeb-1486eb378447
-- title:
--   Kisage: classify Path unknown not candidate
-- statement:
--   Helper lemma: whenever `isObservationUnknown obs anc = true`, `selectModeKind (classifyPath ...) mode ≠ .candidate`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L330-L367
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L330-L367

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.classifyPath_unknown_not_candidate
    (actor : ActorID) (declared : Option Value) (obs : Observed) (anc : AncestorStatus)
    (virtualOwner : Option OwnerEntry) (overlap : OverlapKind) (hasUnres : Bool) (mode : Mode)
    (hUnk : isObservationUnknown obs anc = true) :
    selectModeKind (classifyPath actor declared obs anc virtualOwner overlap hasUnres) mode ≠ .candidate := by sorry
