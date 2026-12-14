-- Prove2me | Theorems.hex_f9.hex_ad.Thm_NPcoNP_P_subset_coNP
-- name    : NPcoNP.P_subset_coNP
-- status  : Proved
-- author  : @LG
-- created : 2026-12-13T00:56:00.883368+00:00
-- url     : https://prove2.me/theorems/f9ad1124-c2c2-5a4a-a19e-06dbd217ec72
-- title:
--   Textbook — P ⊆ coNP
-- statement:
--   P is contained in coNP, since P is closed under complement and P ⊆ NP. A textbook fact (formal-conjectures).
-- source:
--   https://lefttosolve.com/p/ComplexityTheory.NP_ne_coNP ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_c3.hex_fc.Def_FC_BitstringEncoding
import Definitions.hex_a9.hex_f0.Def_FC_Complexity

namespace NPcoNP
open Set
theorem P_subset_coNP : P ⊆ coNP := by sorry
end NPcoNP
