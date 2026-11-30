-- Prove2me | Theorems.hex_fd.hex_68.Thm_Scott1982_InfoSys_ApproximableMap_fixChain_subset_pre_fixed
-- name    : Scott1982.InfoSys.ApproximableMap.fixChain_subset_pre_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:05.68194+00:00
-- url     : https://prove2.me/theorems/fd6807cc-1e47-569e-8b32-a25a75955ad0
-- title:
--   Approximable Map: fix Chain subset pre fixed
-- statement:
--   A `w`-chain under tokens from `f` stays inside a pre-fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L213-L246
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L213-L246

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap

theorem Scott1982.InfoSys.ApproximableMap.fixChain_subset_pre_fixed (f : ApproximableMap A A) (x : A.Element)
    (hpre : f.toElement x ≤ x) {w : Finset (FunToken A A)}
    (hw : ↑w ⊆ (approxMap_toElement A A f).carrier) {n : Nat} {u : Finset α}
    (h : FixChain A w n u) : ↑u ⊆ x.carrier := by sorry
