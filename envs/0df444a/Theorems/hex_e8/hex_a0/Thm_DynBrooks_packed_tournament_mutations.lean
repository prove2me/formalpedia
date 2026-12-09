-- Prove2me | Theorems.hex_e8.hex_a0.Thm_DynBrooks_packed_tournament_mutations
-- name    : DynBrooks.packed_tournament_mutations
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:00:13.789251+00:00
-- url     : https://prove2.me/theorems/e8a0abcc-150b-54be-90fb-4da42793c952
-- title:
--   Packed insertion and swap-delete preserve the exact key set and the minimum tournament
-- statement:
--   A packed array holds arbitrary keys at positions $1,\ldots,n$. A parallel cache stores subtree minima under the parent map $i\mapsto\lfloor i/2\rfloor$. For a nonempty array the root contains an actual occupied key no greater than any other. Appending a key $v$ and repairing its ancestors preserves the cache invariant and changes the represented key set from $K$ to $K\cup\{v\}$. If occupied keys are distinct, deleting any chosen position by moving the former last key into its vacancy gives exactly $K\setminus\{k_i\}$, and at most two ancestor repairs restore all subtree minima. Each repair beginning at $i$ visits at most $$\lceil\log_2(i+2)\rceil$$ positions. In particular removing the least key requires no ordering of the underlying array and moves at most one other key, which limits the number of reverse directory references that change.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original proof for the minimum-key pop requirement and the logarithmic bank-operation budget.

import Definitions.hex_84.hex_54.Def_DynBrooks_PackedTournament

namespace DynBrooks

theorem packed_tournament_mutations :
    (∀ i, (tournamentPath i).length ≤ Nat.clog 2 (i+2)) ∧
    ∀ n (keys cache : ℕ → ℕ), TournamentValid n keys cache →
      (0 < n → cache 1 ∈ denseKeys n keys ∧ ∀ k ∈ denseKeys n keys, cache 1 ≤ k) ∧
      (∀ v, TournamentValid (n+1) (insertedKeys n keys v) (insertedCache n keys cache v) ∧
        denseKeys (n+1) (insertedKeys n keys v) = insert v (denseKeys n keys)) ∧
      (∀ i, 0 < i → i ≤ n → Set.InjOn keys (Set.Icc 1 n) →
        TournamentValid (n-1) (erasedKeys n keys i) (erasedCache n keys cache i) ∧
          denseKeys (n-1) (erasedKeys n keys i) = (denseKeys n keys).erase (keys i)) := by sorry

end DynBrooks
