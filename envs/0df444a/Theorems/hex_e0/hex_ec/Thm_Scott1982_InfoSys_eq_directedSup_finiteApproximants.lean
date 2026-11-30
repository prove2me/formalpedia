-- Prove2me | Theorems.hex_e0.hex_ec.Thm_Scott1982_InfoSys_eq_directedSup_finiteApproximants
-- name    : Scott1982.InfoSys.eq_directedSup_finiteApproximants
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:19.146138+00:00
-- url     : https://prove2.me/theorems/e0ecfa18-e6d6-582c-9065-2bee9ef99942
-- title:
--   Info Sys: eq directed Sup finite Approximants
-- statement:
--   **Factoid 4.5 / algebraicity.** `x` is the directed lub of its finite approximants.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid45.lean#L64-L78
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid45.lean#L64-L78

import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.eq_directedSup_finiteApproximants (x : sys.Element) :
    x = sys.directedSup (sys.finiteApproximants x)
      (sys.nonempty_finiteApproximants x) (sys.directed_finiteApproximants x) := by sorry
