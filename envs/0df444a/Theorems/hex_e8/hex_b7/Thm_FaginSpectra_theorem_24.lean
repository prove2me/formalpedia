-- Prove2me | Theorems.hex_e8.hex_b7.Thm_FaginSpectra_theorem_24
-- name    : FaginSpectra.theorem_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:14.444245+00:00
-- url     : https://prove2.me/theorems/e8b7eeb9-9d4a-52d9-a5a7-8788cdf7e493
-- title:
--   Theorem 24 (corrected: P, NP with time $(l+1)^k$): $\mathrm{NP}=\mathrm P$ iff one-tape NTM time $T$ is one-tape DTM time $T^k$
-- statement:
--   $\mathrm{NP}=\mathrm P$ iff there is a constant $k$ such that for every countable function $T$ with $T(l)\ge l+1$ for each $l$ and every language $A$ recognized by a nondeterministic one-tape Turing machine in time $T$, $A$ is recognized by a deterministic one-tape Turing machine in time $l\mapsto T(l)^k$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - reading: T countable: a positive integer c and a two-tape deterministic machine that operates in time cT which, for each l and each word of length l as input, halts with a string of at least T(l) tallies on its second tape (p. 52) → CountableFn T: a two-tape deterministic NTM Bool, a tally symbol and c > 0 such that on every input word over {0,1} of length l the machine halts (q_A or q_R) within c·T(l) steps with at least T(l) occurrences of the tally symbol on tape 2; reason: the input alphabet is not given and only the input length matters; 'operates in time cT' constrains accepted words only, which is void for a machine halting in q_R, so it is read as a bound on the halting time
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 24, p. 67 (PDF 26)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_f2.hex_4c.Def_FaginSpectra_Countable

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 24 (p. 67, PDF 26). `NP = P` iff there is a constant `k` such that, for every
countable `T` with `T(l) ≥ l + 1` for each `l` and every language `A` recognized by a
nondeterministic one-tape Turing machine in time `T`, `A` is recognized by a deterministic
one-tape Turing machine in time `Tᵏ`. -/
theorem theorem_24 :
    NPeqP ↔ ∃ k : ℕ, ∀ T : ℕ → ℕ, CountableFn T → (∀ l, l + 1 ≤ T l) →
      ∀ (α : Type) [Finite α] (A : Set (List α)), NRecTime1 A T →
        DRecTime1 A (fun l => T l ^ k) := by sorry

end FaginSpectra
