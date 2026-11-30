-- Prove2me | Theorems.hex_60.hex_ba.Thm_Couret_Certificate_class_row_84
-- name    : Couret.Certificate.class_row_84
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:36:47.502328+00:00
-- url     : https://prove2.me/theorems/60ba3dd2-67c7-4a1e-b11e-d94fa39c2590
-- title:
--   Quotient certificate facts for class 84
-- statement:
--   For class $c=84$ in the specified 101-class quotient automaton over eight input symbols, all next-state indices are less than 101, its representative index is less than 147, and that representative belongs to class $c$. For each different class $d$, the prescribed separating word gives different final outputs when run from $c$ and $d$; for every class $d$, that word has length at most two.
--
--   $$0\le c=84<101.$$
--
--   This certifies one row of the explicit quotient and its distinguishing-word table.
-- source:
--   Alexandre Couret, Certified minimal memory for a divisor-residue presence observable modulo 30, https://zenodo.org/records/23989640; archive Couret_BC_MOD30_Companion_20261105.zip, SHA-256 9bb2678164c63a9e47c192093f5ce9deb1b7b74a1f1c8fecc77f305a408266a2; file source/S4/ClassCheck12.lean, lines 7–7; source file SHA-256 5d80c423cc8259445e6fcc2a45443cf39d99bcccd210999137982b5d10b195aa; theorem Couret.Certificate.class_row_84

import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Std
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace Couret
namespace Certificate

theorem class_row_84 : ClassFacts 84 := by sorry








end Certificate
end Couret
