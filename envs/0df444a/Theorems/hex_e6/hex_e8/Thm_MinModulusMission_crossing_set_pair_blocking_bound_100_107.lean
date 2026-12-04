-- Prove2me | Theorems.hex_e6.hex_e8.Thm_MinModulusMission_crossing_set_pair_blocking_bound_100_107
-- name    : MinModulusMission.crossing_set_pair_blocking_bound_100_107
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T21:23:33.377984+00:00
-- url     : https://prove2.me/theorems/e6e8a209-5077-4a76-ab4f-7a6d6b77bc51
-- title:
--   Crossing set pairs block at most 100/107 of the cube
-- statement:
--   Let $F$ be a finite family of disjoint pairs $(P,Q)$ of subsets of a $t$-element set, with $P$ nonempty and $|Q|\le|P|+1$. Assume that, for any distinct pairs $r,s$, the inequality $|P_r|-|Q_r|\le|P_s|-|Q_s|$ implies $Q_r\cap P_s\ne\varnothing$. Let $\mathrm{Blocked}(F)$ be the cube rows containing some $P$ and avoiding the corresponding $Q$. Then
--   $$107\,|\mathrm{Blocked}(F)|\le100\cdot2^t.$$
--   This improves the earlier $384/397$ bound with exactly the same crossing and size hypotheses. In particular it applies to the blocking families arising outside a top doubling cycle.
-- source:
--   New proof, 2026-10-15. Uses the Proved nonsingleton theorem 18abbb6d-ab8c-4a73-a828-240f66d3f142 and the symmetric Bollobas set-pair inequality.

import Mathlib

theorem MinModulusMission.crossing_set_pair_blocking_bound_100_107 (t : ℕ)
    (F : Finset (Finset (Fin t) × Finset (Fin t)))
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ r.1.Nonempty ∧ r.2.card ≤ r.1.card + 1)
    (hcross : ∀ r ∈ F, ∀ r' ∈ F, r ≠ r' →
      (r.1.card : ℤ) - r.2.card ≤ (r'.1.card : ℤ) - r'.2.card → (r.2 ∩ r'.1).Nonempty) :
    107 * ((Finset.univ : Finset (Finset (Fin t))).filter
      (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card ≤ 100 * 2 ^ t  := by sorry
