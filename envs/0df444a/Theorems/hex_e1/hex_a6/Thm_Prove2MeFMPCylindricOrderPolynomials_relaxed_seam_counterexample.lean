-- Prove2me | Theorems.hex_e1.hex_a6.Thm_Prove2MeFMPCylindricOrderPolynomials_relaxed_seam_counterexample
-- name    : Prove2MeFMPCylindricOrderPolynomials.relaxed_seam_counterexample
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:20.448358+00:00
-- url     : https://prove2.me/theorems/e1a6ff1a-be12-5ee3-845b-cd7cbd0ed71e
-- title:
--   The acyclic 13-cell example has linear coefficient −1/17160
-- statement:
--   The listed shape satisfies the displayed relaxed seams, has no directed cell cycle, and has exactly 13 cells. Its order polynomial has coefficient −1/17160 at degree one. [Original source](https://arxiv.org/abs/2503.16403) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fmp-cylindric/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fmp-cylindric/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fmp-cylindric/FORMALIZATION.md)
-- source:
--   Ferroni–Morales–Panova, Conjecture 7.9 and §7.2, displayed seam inequalities (7.1), https://arxiv.org/abs/2503.16403

import Definitions.hex_ca.hex_26.Def_Prove2MeFMPCylindricOrderPolynomials

open Prove2MeFMPCylindricOrderPolynomials

open scoped BigOperators

theorem Prove2MeFMPCylindricOrderPolynomials.relaxed_seam_counterexample :
    Relaxed exampleShape ∧ Acyclic exampleShape ∧ Fintype.card (Cell exampleShape)=13 ∧
    ∃ p : Polynomial ℚ, Counts exampleShape p ∧ p.coeff 1=-(1 : ℚ)/17160 := by sorry
