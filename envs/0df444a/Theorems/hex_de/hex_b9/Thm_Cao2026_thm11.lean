-- Prove2me | Theorems.hex_de.hex_b9.Thm_Cao2026_thm11
-- name    : Cao2026.thm11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:48:16.895366+00:00
-- url     : https://prove2.me/theorems/deb9acd7-be6b-5f1f-bb5e-ebcda38316a2
-- title:
--   Theorem 1.1: $\mathrm{RDIEP}_n\ne\mathrm{SDIEP}_n$ for all $n\ge4$
-- statement:
--   For every $n\ge4$, $\mathrm{RDIEP}_n\ne\mathrm{SDIEP}_n$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Theorem 1.1

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem thm11 (n : ℕ) (hn : 4 ≤ n) : RDIEP n ≠ SDIEP n := by sorry

end Cao2026
