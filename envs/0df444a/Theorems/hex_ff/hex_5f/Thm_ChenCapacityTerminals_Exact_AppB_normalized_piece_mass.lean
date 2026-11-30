-- Prove2me | Theorems.hex_ff.hex_5f.Thm_ChenCapacityTerminals_Exact_AppB_normalized_piece_mass
-- name    : ChenCapacityTerminals.Exact.AppB.normalized_piece_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:33:53.735136+00:00
-- url     : https://prove2.me/theorems/ff5f2f57-0b7c-5082-9449-b7c56f77f697
-- title:
--   Proposition B.1: a piece has normalized mass $a(Z)\le 2d+(n/M)\sum\deg^-<3d$
-- statement:
--   This is the normalized-mass bound in the proof of Proposition B.1 ("The separator marks"): "Finally, with normalized masses, any such piece $Z$ satisfies $a(Z)\le 2d+(n/M)\sum_{v\in Z}\deg^-(v)<3d$."
--
--   Use the normalized masses of Section 4.1, $a(v)=1+\lceil n\deg^-(v)/M\rceil$, with $M=m+n$ and $n\ge1$. The construction has $M>18n$. Let $Z$ be a piece of $d\ge1$ vertices whose indegrees total at most $9d$. This covers both piece types:
--   - a block piece has indegree-plus-one mass at most $3d$, so its indegrees total at most $2d$;
--   - the base piece has mass below $10d$, so its indegrees total less than $9d$.
--
--   Then
--   $$a(Z)\le 2d+\frac nM\sum_{v\in Z}\deg^-(v)<3d .$$
--   So neither piece reaches the separator threshold $3d$ of Section 4.1.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1, paragraph 'The separator marks': 'Finally, with normalized masses, any such piece Z satisfies a(Z) <= 2d + (n/M) sum deg^-(v) < 3d', with 18 < M/n < 60.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppB

open Finset in
theorem normalized_piece_mass {α : Type} (Z : Finset α) (deg : α → ℕ) (n M d : ℕ) (hn : 1 ≤ n)
    (hM : 18 * n < M) (hZ : Z.card = d) (hd : 1 ≤ d)
    -- the piece's indegrees total at most 9d (a block piece has at most 2d, the base piece < 9d)
    (hdeg : Z.sum deg ≤ 9 * d) :
    -- with normalized masses a(v) = 1 + ⌈n deg⁻(v) / M⌉:
    ((Z.sum fun v => 1 + ⌈(n : ℝ) * deg v / M⌉₊ : ℕ) : ℝ) ≤
        2 * d + (n : ℝ) / M * (Z.sum deg : ℕ) ∧
    (Z.sum fun v => 1 + ⌈(n : ℝ) * deg v / M⌉₊) < 3 * d := by sorry

end ChenCapacityTerminals.Exact.AppB
