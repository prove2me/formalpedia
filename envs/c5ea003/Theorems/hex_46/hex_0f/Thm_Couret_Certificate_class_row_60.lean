-- Prove2me | Theorems.hex_46.hex_0f.Thm_Couret_Certificate_class_row_60
-- name    : Couret.Certificate.class_row_60
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:36:28.537918+00:00
-- url     : https://prove2.me/theorems/460f35bb-392d-494d-ac3b-046fbf0abd95
-- title:
--   Quotient certificate for class 60
-- statement:
--   For the fixed quotient class $c=60$ among the 101 classes, every one-symbol transition has index below 101; its designated representative has state index below 147 and belongs to class $c$. For every other class $d$, the supplied separating word produces different outputs when run from $c$ and $d$. For every class $d$, including $d=c$, that word has length at most two.
--
--   $$|w(c,d)|\le 2.$$
--
--   This finite certificate supplies representative validity and short distinguishing experiments for this particular quotient class.
-- source:
--   Alexandre Couret, Certified minimal memory for a divisor-residue presence observable modulo 30, https://zenodo.org/records/23989640; archive Couret_BC_MOD30_Companion_20261105.zip, SHA-256 9bb2678164c63a9e47c192093f5ce9deb1b7b74a1f1c8fecc77f305a408266a2; file source/S4/ClassCheck08.lean, lines 11–11; source file SHA-256 43975a315ea9ae509627f12119e0c20170de72e93bcf6b24d49a5dd35a0f1424; theorem Couret.Certificate.class_row_60

import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Std
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace Couret
namespace Certificate

theorem class_row_60 : ClassFacts 60 := by sorry




end Certificate
end Couret
