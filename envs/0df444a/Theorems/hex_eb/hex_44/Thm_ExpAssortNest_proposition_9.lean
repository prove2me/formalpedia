-- Prove2me | Theorems.hex_eb.hex_44.Thm_ExpAssortNest_proposition_9
-- name    : ExpAssortNest.proposition_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:26:05.13459+00:00
-- url     : https://prove2.me/theorems/eb443ed5-4e7a-5d68-8e7a-13e8bad5a362
-- title:
--   Proposition 9 — nest deductions without outside option
-- statement:
--   For the model (6) without outside option, suppose Assumptions 1 and 4 hold and $S\in F$. For all $i\in S$:
--   I. if $N(i)\subseteq S$ then $\mathrm{BF}(i,S)\le\mathrm{BF}(k,S)$ for all $k\in S$, and $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)$ for every $j\in S$ with $N(j)\subseteq S$;
--   II. if $N(i)\not\subseteq S$ then for $j\in S\setminus\{i\}$, $N(i)=N(j)$ iff $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)$;
--   and if $j\in S$ with $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)>\min_{k\in S}\mathrm{BF}(k,S)$ then $N(i)=N(j)$; if $j\in S$ with $\mathrm{BF}(i,S)\neq\mathrm{BF}(j,S)$ then $N(i)\neq N(j)$.
--   Moreover, if $N(i)\subseteq S$ for some $i\in S$ then $\mathrm{minBF}(S)=\bigcup_{N\in\mathcal N,\,N\subseteq S}N$; otherwise, for nonempty $S$, there is a nest $N\not\subseteq S$ with $\mathrm{minBF}(S)\subsetneq N$, indeed $\mathrm{minBF}(S)=N\cap S$.
--
--   Differences from the source:
--   - generalization: S ∈ S, the Section 3 design → S ∈ F for any finite family F of assortments on which Assumption 4 holds; reason: the statement and proof use only Assumptions 1 and 4 at S; F = design σ is the source's case
--   - generalization: otherwise minBF(S) ⊊ N for a single nest N not contained in S → ∃ N ∈ 𝒩, N ⊄ S, minBF(S) ⊊ N and minBF(S) = N ∩ S; reason: a stronger conclusion that contains the printed one; the equality follows from part II and makes the nest unique
--   - reading: the minBF bullet, stated without a quantifier on S → its 'otherwise' case is stated for nonempty S; reason: for S = ∅ there is no item and minBF(∅) = ∅ is contained in no nest when n = 0; the proposition is about items i ∈ S
--   - encoding: BF(i,S) > min_{k∈S} BF(k,S) → ∃ k ∈ S, BF(k,S) < BF(i,S); reason: equivalent for finite S containing i
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
--   - encoding: λ_N = 0 nests carry a nest-level preference weight v_N (positivity implicit: it is a preference weight) → field vNest_pos: v_N > 0 for nests with λ_N = 0; reason: only excludes v_N ≤ 0, for which φ(·,[n]) is not a probability or BF(i,S) divides by 0
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Proposition 9, p. 18

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_bb.hex_4f.Def_ExpAssortNest_NestedLogitNoOutside
import Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor
import Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability
import Definitions.hex_66.hex_4f.Def_ExpAssortNest_GeneralPosition

namespace ExpAssortNest

/-- **Proposition 9** (Nest Deductions without Outside Option; Yu, Ma and Zhao, Experimental
Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Proposition 9,
p. 18). Under Assumptions 1 and 4 and the model (6) without outside option, take any `S ∈ S`.
For all `i ∈ S`:
I. if `N(i) ⊆ S` then `BF(i, S) ≤ BF(k, S)` for all `k ∈ S` (in particular `BF(i, S)` is the
same for all items `i` with `N(i) ⊆ S`);
II. if `N(i) ⊈ S` then for `j ∈ S \ {i}`, `N(i) = N(j)` iff `BF(i, S) = BF(j, S)`.
Deductions: with `minBF(S) := argmin_{k ∈ S} BF(k, S)`, if `N(i) ⊆ S` for some `i ∈ S` then
`minBF(S) = ⋃_{N ∈ 𝒩 : N ⊆ S} N`; otherwise `minBF(S) ⊊ N` for a single nest `N` not contained
in `S`. If `i, j ∈ S` and `BF(i, S) = BF(j, S) > min_{k ∈ S} BF(k, S)` then `N(i) = N(j)`; if
`i, j ∈ S` and `BF(i, S) ≠ BF(j, S)` then `N(i) ≠ N(j)`.

**Formalization Note.** `S` ranges over an arbitrary finite family `F` on which Assumption 4
holds (the paper's `F` is the Section 3 design). `M.bfNo` is the boost factor of eq. (6);
`BF(i, S) > min_{k ∈ S} BF(k, S)` is written `∃ k ∈ S, BF(k, S) < BF(i, S)`. The "otherwise"
case of the `minBF` bullet is stated for nonempty `S` (for `S = ∅` the proposition quantifies
over no item) and also gives `minBF(S) = N ∩ S`. -/
theorem proposition_9 {n : ℕ} (M : NestedLogit n) (F : Finset (Finset (Fin n)))
    (h1 : M.Identifiable) (h4 : M.GeneralPosition F) (S : Finset (Fin n)) (hS : S ∈ F) :
    (∀ i ∈ S,
      (M.nest i ⊆ S → (∀ k ∈ S, M.bfNo S i ≤ M.bfNo S k) ∧
        ∀ j ∈ S, M.nest j ⊆ S → M.bfNo S i = M.bfNo S j) ∧
      (¬ M.nest i ⊆ S → ∀ j ∈ S, j ≠ i → (M.nest i = M.nest j ↔ M.bfNo S i = M.bfNo S j)) ∧
      (∀ j ∈ S, M.bfNo S i = M.bfNo S j → (∃ k ∈ S, M.bfNo S k < M.bfNo S i) →
        M.nest i = M.nest j) ∧
      (∀ j ∈ S, M.bfNo S i ≠ M.bfNo S j → M.nest i ≠ M.nest j)) ∧
    ((∃ i ∈ S, M.nest i ⊆ S) →
      minBF M.bfNo S = (M.P.parts.filter (fun N => N ⊆ S)).biUnion id) ∧
    (S.Nonempty → (¬ ∃ i ∈ S, M.nest i ⊆ S) →
      ∃ N ∈ M.P.parts, ¬ N ⊆ S ∧ minBF M.bfNo S ⊂ N ∧ minBF M.bfNo S = N ∩ S) := by sorry

end ExpAssortNest
