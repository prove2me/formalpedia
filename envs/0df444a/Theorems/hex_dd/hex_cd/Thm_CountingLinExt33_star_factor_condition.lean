-- Prove2me | Theorems.hex_dd.hex_cd.Thm_CountingLinExt33_star_factor_condition
-- name    : CountingLinExt33.star_factor_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:24:47.184186+00:00
-- url     : https://prove2.me/theorems/ddcd27f4-8121-4751-95aa-72049d912873
-- title:
--   §4 remark — $G[C]-S$ has at most $5|S|$ isolated vertices
-- statement:
--   Let $G$ be a simple graph and $f:C\to C$ a map as in Lemma 6 ($vf(v)\in E$, $f(v)\neq v$, $|f^{-1}(u)|\le 5$). For every $S\subseteq C$, each isolated vertex $v$ of $G[C]-S$ has $f(v)\in S$, and hence $G[C]-S$ has at most $5|S|$ isolated vertices.
--
--   **Formalization Note** The statement is the bound on the number of vertices of $C\setminus S$ with no neighbor in $C\setminus S$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §4, p. 9 (remark after the proof of Lemma 7, the hypothesis of the star-factor theorem of Amahashi and Kano)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem star_factor_condition (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (hf : IsStarMap G C f) (S : Finset (Fin n)) (hS : S ⊆ C) :
    Set.ncard {v : Fin n | v ∈ C \ S ∧ ∀ w ∈ C \ S, ¬ G.Adj v w} ≤ 5 * S.card := by sorry

end CountingLinExt33
