-- Prove2me | Theorems.hex_12.hex_33.Thm_HypersmoothCounterexamples_Comparisons_finite_alphabet_separation
-- name    : HypersmoothCounterexamples.Comparisons.finite_alphabet_separation
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:21.953556+00:00
-- url     : https://prove2.me/theorems/1233646e-cc41-4834-809e-0282432f3f4c
-- title:
--   Theorem 5.1 — Finite alphabet collapse and strict shift separations
-- statement:
--   For an alphabet $A$, $S_d(A)$ is the common-future relation on $A^{\mathbb N^d}$. Write $B_d=S_d(2)$, $I_d=S_d(\mathbb N)$, and $C_d=S_d(2^{\mathbb N})$.
--
--   For $d\ge2$ and every nonempty finite alphabet $A$,
--   $I_d\not\le_B S_d(A)$. In particular $B_d<_B I_d$.
--   For every $d\ge1$, $I_{d+1}\not\le_B C_d$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 5.1 (cmp:finite), TeX line 617

import Definitions.hex_50.hex_05.Def_QuadrantSlides20261127
set_option autoImplicit false
universe u
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.finite_alphabet_separation :
    (∀ (d : ℕ) (A : Type u) [MeasurableSpace A] [DiscreteMeasurableSpace A]
      [Finite A] [Nonempty A], 2 ≤ d → ¬ BorelReducible (ShiftRel d ℕ) (ShiftRel d A)) ∧
    (∀ d : ℕ, 2 ≤ d → BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ)) ∧
    (∀ d : ℕ, 1 ≤ d → ¬ BorelReducible (ShiftRel (d + 1) ℕ) (ShiftRel d Cantor)) := by sorry
