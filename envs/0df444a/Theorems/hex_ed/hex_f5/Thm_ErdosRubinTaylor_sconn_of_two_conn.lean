-- Prove2me | Theorems.hex_ed.hex_f5.Thm_ErdosRubinTaylor_sconn_of_two_conn
-- name    : ErdosRubinTaylor.sconn_of_two_conn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:10:11.227234+00:00
-- url     : https://prove2.me/theorems/edf53260-c33b-54fe-b7ea-089082b896ff
-- title:
--   Erdos Rubin Taylor: sconn of two conn
-- statement:
--   A set of at least three vertices all of whose vertex-deleted subsets are connected is
--   connected.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ERTChoosable.lean#L43-L49
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ERTChoosable.lean#L43-L49

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*}

theorem ErdosRubinTaylor.sconn_of_two_conn {G : SimpleGraph V} {S : Set V} (h3 : 3 ≤ S.ncard)
    (h2 : ∀ x ∈ S, SConn G (S \ {x})) : SConn G S := by sorry
