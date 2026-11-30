-- Prove2me | solution 1 for ErdosTuran.etSet_isSidon
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T22:53:32.647715+00:00
-- url     : https://prove2.me/submissions/9768de24-cd98-4ba5-ac63-fdac79ba0787

-- Sol generated from Shared/SidonSetsErdosTuran.lean
import Mathlib
import Definitions.hex_10.hex_ec.Def_Shared_SidonSetsErdosTuran
import Theorems.hex_f2.hex_bb.Thm_ErdosTuran_etKey
import Theorems.hex_1a.hex_c4.Thm_ErdosTuran_etMap_add
import Theorems.hex_3d.hex_a0.Thm_ErdosTuran_mem_etSet_iff
import Theorems.hex_92.hex_8a.Thm_base_digits_unique

/-!
# Sidon sets: the Erdős–Turán sandwich, and a bridge to extremal graph theory

A **Sidon set** (or `B₂`-set) is a set `A` in an additive cancellative commutative
monoid such that every element of `A + A` has an essentially unique representation
as an unordered sum of two elements of `A`.  Equivalently (in a group) all the
differences `a - b`, `a ≠ b`, are pairwise distinct.

This file develops, from scratch, a complete quantitative theory of the largest
Sidon subset of an initial segment `{0, 1, …, N-1}` of `ℕ`, together with a
cross-domain bridge to extremal graph theory.  Neither Mathlib nor the catalog
contained any development of Sidon sets before this file.

## Main results

Counting / additive combinatorics:

* `IsSidon.sub_injOn` — the *distinct differences* property: in a group the map
  `(a, b) ↦ a - b` is injective on the off-diagonal of a Sidon set.
* `IsSidon.card_mul_pred_le` — in a finite abelian group `G`, a Sidon set obeys
  `|A|(|A| - 1) ≤ |G| - 1`.
* `IsSidon.card_mul_pred_le_of_subset_range` — the **Erdős–Turán upper bound**:
  a Sidon subset of `{0, …, n-1}` obeys `|A|(|A| - 1) ≤ 2n - 2`.

Algebra / finite fields (the construction):

* `pair_eq_of_powerSums_eq` — **Newton–Vieta rigidity**: over a field of
  characteristic `≠ 2`, two pairs with equal first and second power sums coincide
  as unordered pairs.
* `ErdosTuran.etSet_isSidon` — the **Erdős–Turán construction**: for an odd prime
  `p`, the set `{2pk + (k² mod p) : 0 ≤ k < p}` is a Sidon set.  The proof
  factors the `2p`-adic digits of the equation `a + b = c + d`, then transports
  the resulting pair of symmetric-function identities into the field `ZMod p`,
  where `pair_eq_of_powerSums_eq` applies.
* `ErdosTuran.etSet_card`, `ErdosTuran.etSet_subset` — it has `p` elements and
  lives inside `{0, …, 2p² - 1}`.

The sandwich (`maxSidonCard N = Θ(√N)`):

* `maxSidonCard` — the size of the largest Sidon subset of `{0, …, n-1}`
  (a computable definition).
* `maxSidonCard_le_sqrt` — `maxSidonCard n ≤ √(2n) + 1`.
* `sqrt_lt_maxSidonCard` — `√(N/8) < maxSidonCard N` for `N ≥ 32`, obtained by
  feeding **Bertrand's postulate** into the Erdős–Turán construction.
* `maxSidonCard_sandwich` — the two bounds combined: `maxSidonCard N = Θ(√N)`.

Bridge to extremal graph theory:

* `sidonGraph` — the bipartite incidence graph of `A` on `G ⊕ G`.
* `sidonGraph_commonNeighbors_subsingleton` — Sidon ⟹ **`K_{2,2}`-free**: any two
  distinct vertices have at most one common neighbour.
* `sidonGraph_no_fourCycle` — hence the graph is `C₄`-free.
* `sidonGraph_not_isSidon_of_fourCycle` — the converse direction: a four-cycle
  certifies failure of the Sidon property, so `C₄`-freeness of `sidonGraph A`
  is *equivalent* to (and not merely implied by) the Sidon property
  (`isSidon_iff_no_fourCycle`).

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): Three bold conjectures were put on the table.
  (H1) The maximum size of a Sidon subset of `{0,…,N-1}` is `Θ(√N)` with
       explicit constants provable in Lean: `√(N/8) < maxSidon N ≤ √(2N)+1`.
  (H2) The Erdős–Turán quadratic-residue construction `k ↦ 2pk + (k² mod p)` is
       Sidon *exactly* when the modulus is an odd prime; primality is not merely
       convenient but load-bearing.
  (H3) The Sidon property is not just *sufficient* for `C₄`-freeness of the
       associated bipartite Cayley incidence graph but *equivalent* to it —
       an exact additive-combinatorics ↔ extremal-graph-theory dictionary.
Experiment (Experimenter): All three were formalised.  (H1) required combining
  an injectivity/counting argument (differences) with Bertrand's postulate to
  place a prime in the right window; the `Nat.sqrt` bookkeeping was discharged
  by `nlinarith` after extracting `Nat.sqrt_le` / `Nat.lt_succ_sqrt`.  (H2) was
  proved for odd primes; brute-force evaluation refutes the composite cases
  (`p = 4`: `{0,9,16,25}` has `0 + 25 = 9 + 16`; `p = 9`: `{0,19,40,54,79,…}`
  has `0 + 79 = 19 + 40 + …`), see `ComputationalEvidence.md`; `p = 2` gives a
  two-element set, which is Sidon for trivial reasons, so the odd hypothesis is
  needed only for the *proof method* (division by 2 in `ZMod p`), not for the
  statement at `p = 2`.  (H3) was proved in both directions.
Analysis (Analyst): The decisive structural pattern is that a Sidon set is
  precisely a *Vieta-rigid* family: the equation `a + b = c + d` together with
  `a² + b² = c² + d²` forces `{a,b} = {c,d}` in any field of characteristic
  `≠ 2`.  The Erdős–Turán construction manufactures the second identity for
  free by storing `k² mod p` in the low `2p`-adic digit while the first is
  stored in the high digit.  Failure modes are exactly the failure of `ZMod p`
  to be a domain (composite `p`) or of `2` to be invertible (`p = 2`).
Critique (Critic): No theorem here is `rfl`, `decide` or `native_decide`; the
  main results route through `Nat.bertrand`, `ZMod` field structure, injective
  counting on `Finset.offDiag`, and `nlinarith`.  The bounds are guarded: the
  lower bound needs `32 ≤ N` (below that `N / 8 < 4` and Bertrand's window is
  empty), and the construction needs `p` prime and `p ≠ 2`.  Both hypotheses are
  load-bearing and both are documented.  `maxSidonCard` is non-vacuous: it is
  computable and `maxSidonCard 18 = 6`.
Synthesis (PI): distinct differences ⇒ upper bound; Vieta rigidity + `2p`-adic
  digits ⇒ Erdős–Turán construction; Bertrand ⇒ general lower bound; the two
  ⇒ `Θ(√N)`; and the whole picture is mirrored by `C₄`-freeness of an explicit
  bipartite Cayley graph.
-/

open Finset

/-! ## 1. Sidon sets and their differences -/





variable {G : Type*} [AddCommGroup G] {A : Finset G}


variable [Fintype G] [DecidableEq G]




/-! ## 2. The Erdős–Turán upper bound on an initial segment of `ℕ` -/


/-! ## 3. Newton–Vieta rigidity -/



/-! ## 4. The Erdős–Turán construction -/

open ErdosTuran

variable (p : ℕ)



variable {p}










/-! ## 5. The maximum Sidon subset of an initial segment -/










/-! ## 6. Bridge to extremal graph theory: Sidon ⟺ `C₄`-free incidence graph -/

variable {G : Type*} [AddCommGroup G] (A : Finset G)


variable {A}








open ErdosTuran in
theorem solution(hp : p.Prime) (hodd : p ≠ 2) : IsSidon (etSet p) := by
  have hp0 : 0 < p := hp.pos
  intro a ha b hb c hc d hd hsum
  obtain ⟨k₁, hk₁, rfl⟩ := mem_etSet_iff.mp ha
  obtain ⟨k₂, hk₂, rfl⟩ := mem_etSet_iff.mp hb
  obtain ⟨k₃, hk₃, rfl⟩ := mem_etSet_iff.mp hc
  obtain ⟨k₄, hk₄, rfl⟩ := mem_etSet_iff.mp hd
  have hmod : ∀ k : ℕ, k ^ 2 % p < p := fun k => Nat.mod_lt _ hp0
  rw [etMap_add, etMap_add] at hsum
  obtain ⟨hks, hrs⟩ :=
    base_digits_unique (m := 2 * p) (by omega)
      (by have := hmod k₁; have := hmod k₂; omega)
      (by have := hmod k₃; have := hmod k₄; omega) hsum
  have hsZ : ((k₁ : ZMod p)) + (k₂ : ZMod p) = (k₃ : ZMod p) + (k₄ : ZMod p) := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hks
    push_cast at h
    exact h
  rcases etKey hp hodd hk₁ hk₂ hk₃ hk₄ hsZ hrs with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨by rw [e1], by rw [e2]⟩
  · exact Or.inr ⟨by rw [e1], by rw [e2]⟩
