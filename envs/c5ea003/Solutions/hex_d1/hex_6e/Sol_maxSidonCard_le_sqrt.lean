-- Prove2me | solution 1 for maxSidonCard_le_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-09T02:16:54.783632+00:00
-- url     : https://prove2.me/submissions/80637d13-7307-4b99-8ae9-961948ab370e

-- Sol generated from Shared/SidonSetsErdosTuran.lean
import Mathlib
import Definitions.hex_10.hex_ec.Def_Shared_SidonSetsErdosTuran
import Theorems.hex_67.hex_e5.Thm_IsSidon_card_mul_pred_le_of_subset_range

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




/-- The empty set is Sidon. -/
theorem isSidon_empty {M : Type*} [AddCancelCommMonoid M] : IsSidon (∅ : Finset M) := by
  intro a ha; exact absurd ha (Finset.notMem_empty a)

variable {G : Type*} [AddCommGroup G] {A : Finset G}


variable [Fintype G] [DecidableEq G]




/-! ## 2. The Erdős–Turán upper bound on an initial segment of `ℕ` -/


/-! ## 3. Newton–Vieta rigidity -/



/-! ## 4. The Erdős–Turán construction -/

open ErdosTuran

variable (p : ℕ)



variable {p}










/-! ## 5. The maximum Sidon subset of an initial segment -/


theorem mem_sidonFilter {n : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.range n) (hA : IsSidon A) :
    A ∈ ((Finset.range n).powerset).filter (fun A => IsSidon A) :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hA⟩


/-- The maximum is attained. -/
theorem exists_maxSidon (n : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.range n ∧ IsSidon A ∧ #A = maxSidonCard n := by
  obtain ⟨A, hA, hsup⟩ :=
    Finset.exists_mem_eq_sup (((Finset.range n).powerset).filter (fun A => IsSidon A))
      ⟨∅, mem_sidonFilter (Finset.empty_subset _) isSidon_empty⟩ Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hsup.symm⟩






/-! ## 6. Bridge to extremal graph theory: Sidon ⟺ `C₄`-free incidence graph -/

variable {G : Type*} [AddCommGroup G] (A : Finset G)


variable {A}








theorem solution(n : ℕ) : maxSidonCard n ≤ Nat.sqrt (2 * n) + 1 := by
  obtain ⟨A, hsub, hA, hcard⟩ := exists_maxSidon n
  by_contra hlt
  push_neg at hlt
  have hb := hA.card_mul_pred_le_of_subset_range hsub
  have hs : 2 * n < (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) := Nat.lt_succ_sqrt (2 * n)
  have h1 : Nat.sqrt (2 * n) + 2 ≤ #A := by omega
  have h2 : (Nat.sqrt (2 * n) + 2) * (Nat.sqrt (2 * n) + 1) ≤ #A * (#A - 1) :=
    Nat.mul_le_mul h1 (by omega)
  have h3 : (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1)
      ≤ (Nat.sqrt (2 * n) + 2) * (Nat.sqrt (2 * n) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : 2 * n - 2 ≤ 2 * n := Nat.sub_le _ _
  linarith
