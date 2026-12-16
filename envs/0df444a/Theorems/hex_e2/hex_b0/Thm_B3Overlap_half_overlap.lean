-- Prove2me | Theorems.hex_e2.hex_b0.Thm_B3Overlap_half_overlap
-- name    : B3Overlap.half_overlap
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:34:19.676804+00:00
-- url     : https://prove2.me/theorems/e2b0b6a9-954d-5210-bca8-c763dba2fb36
-- title:
--   The overlap bound is attained exactly at half overlap
-- statement:
--   Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n$ and $2 \le k \le m \le n$. Some $B$ of size $m$ with largest translate overlap $k$ has $|A + B| = nm - \binom{m}{2} + (m - k)(k - 1)$ if and only if $m \le 2k$. Together with `overlap_bound`, the minimum of $|A + B|$ over such $B$ equals the overlap bound exactly when at least half the points of $B$ can be aligned in one translate of $A$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *When is the overlap bound sharp?* (2026). We found no prior statement of these results in the literature; the arguments are elementary, so a folklore version may exist. Follow-up to the B3Rigidity results on Prove2Me: [`B3Rigidity.rigidity`](https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97) and [`B3Rigidity.sharp`](https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5); the B3 condition is the same definition, `B3Rigidity.IsB3`.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), When is the overlap bound sharp? Translate overlap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity
import Definitions.hex_d9.hex_2d.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.half_overlap {A : Finset ℤ} {k m : ℕ} (h : B3Rigidity.IsB3 A) (hk : 2 ≤ k) (hkm : k ≤ m) (hm : m ≤ #A) :
    (∃ B : Finset ℤ, #B = m ∧ B3Overlap.MaxOverlap A B k ∧
      #(A + B) + m.choose 2 = #A * m + (m - k) * (k - 1)) ↔ m ≤ 2 * k := by sorry
