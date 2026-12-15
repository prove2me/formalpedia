-- Prove2me | Theorems.hex_f3.hex_d8.Thm_Noncomputability_Advances_cutoff_max_iff
-- name    : Noncomputability.Advances.cutoff_max_iff
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:07:24.502382+00:00
-- url     : https://prove2.me/theorems/f3d894d1-4186-516b-8c88-d2b3c5a283e0
-- title:
--   A finite maximum criterion for simultaneous rate deficits
-- statement:
--   Fix a channel, a positive integer $L$ and a real $K$. For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$.
--
--   The inequality
--
--   $$
--   Q-\max_{1\le j\le L}c_j>K
--   $$
--
--   is equivalent to all four inequalities below holding simultaneously at every $1\le j\le L$.
--
--   $$
--   Q-c_j>K,\quad Q-q_j>K,\quad P-p_j>K,\quad C-c_j>K.
--   $$
--
--   This identifies the maximum formulation of the cutoff obstruction with its pointwise version, including the last allowed length.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, Blocklength, lines 211–225.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.cutoff_max_iff (T : Channel) (K : ℝ) (l : ℕ) (hl : 0 < l) :
    K < T.Q - ((Finset.range l).image T.c).max'
      ((Finset.nonempty_range_iff.mpr hl.ne').image T.c) ↔
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j := by sorry
