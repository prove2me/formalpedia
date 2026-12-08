-- Prove2me | Theorems.hex_f3.hex_ff.Thm_PPSLattice_tgLaw_uniform_event_gap
-- name    : PPSLattice.tgLaw_uniform_event_gap
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:31:12.936279+00:00
-- url     : https://prove2.me/theorems/f3ffdb43-598c-5d6c-8b7f-892e1b49d8a7
-- title:
--   Single-coordinate statistical cost of the guarded tag law
-- statement:
--   If 4B+2 is below q, the difference in any Boolean test’s acceptance between a guarded tag and a uniform residue is at most (4B+2)/q.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Lemma 4.20 and the corresponding edge in Theorem 4.26.

import Definitions.hex_07.hex_2f.Def_PPSLattice_round2
import Mathlib
import Definitions.hex_7f.hex_28.Def_PPSLattice_tgLaw
import Definitions.hex_af.hex_4c.Def_PPSLattice_uniformZq

open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

theorem tgLaw_uniform_event_gap {q B : ℕ} (hq : 4*B+2 < q) (test : ZMod q → Bool) :
    |(((tgLaw q B).map test) true).toReal - (((uniformZq q).map test) true).toReal| ≤
      (4*(B : ℝ)+2)/q := by sorry

end PPSLattice
