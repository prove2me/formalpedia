-- Prove2me | Theorems.hex_f5.hex_9b.Thm_Cao2026_lemma21
-- name    : Cao2026.lemma21
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-07T13:30:18.709361+00:00
-- url     : https://prove2.me/theorems/f59bfb49-db37-5418-b042-2ff745b40d51
-- title:
--   Lemma 2.1: the characteristic polynomial of $D_4$
-- statement:
--   $\det(xI_4-D_4)=\tfrac1{20}(x-1)(2x-1)(10x^2+3x-5)$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 2.1

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lemma21 :
    D4.charpoly = C (1 / 20 : ℝ) * ((X - 1) * (2 * X - 1) * (10 * X ^ 2 + 3 * X - 5)) := by sorry

end Cao2026
