-- Prove2me | Theorems.hex_e6.hex_54.Thm_QTimeLock_lemma_5_3
-- name    : QTimeLock.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:00.579488+00:00
-- url     : https://prove2.me/theorems/e654c9c6-77e0-5500-9fef-95fc8df44f18
-- title:
--   Lemma 5.3 — list-one-wayness: $\Pr[(a,x)\in L]\le(1+(p-1)\varepsilon)/2^k$
-- statement:
--   Let $\{U_a\}_{a\in\{0,1\}^k}\subset U(2^n)$ be unitaries satisfying
--   $$|\langle x|U_a^\dagger U_{a'}|x'\rangle|\le\varepsilon$$
--   for any distinct pairs $(a,x),(a',x')\in\{0,1\}^k\times\{0,1\}^n$, and let $p>0$ be an integer and $\varepsilon\ge0$. Consider the following experiment.
--
--   1. The challenger samples independent uniform $a\in\{0,1\}^k$ and $x\in\{0,1\}^n$.
--   2. It sends one copy of $U_a|x\rangle$ to a computationally unbounded adversary.
--   3. The adversary outputs a list $L$ of at most $p$ distinct pairs.
--   4. The adversary wins if $(a,x)\in L$.
--
--   Then the winning probability of any adversary is at most
--   $$\frac{1+(p-1)\varepsilon}{2^k}.$$
--
--   Lemma 5.4 applies this bound to the query addresses of one QROM round.
--
--   Differences from the source:
--   - generalization: the adversary outputs a list of p distinct pairs → a list (set) of at most p pairs; reason: the proof represents the output this way (p. 18); an adversary outputting exactly p pairs is a special case
--   - reading: a computationally unbounded adversary holding one copy of U_a|x⟩ → an arbitrary POVM {M_L} on ℂ^{2^n} indexed by sets L with |L| ≤ p; reason: any measurement with ancillas reduces to a POVM on the received register (Naimark); the proof uses this model
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 17, Lemma 5.3

import Mathlib
import Definitions.hex_98.hex_e8.Def_QTimeLock_Experiments

set_option autoImplicit false

namespace QTimeLock

/-- **Lemma 5.3 (List-one-wayness)** (arXiv:2609.38894v1, p. 17). Let `{U_a}_{a∈{0,1}^k} ⊂ U(2^n)`
satisfy `|⟨x|U_a^† U_{a'}|x'⟩| ≤ ε` for any distinct pairs `(a, x) ≠ (a', x')`, with `ε ≥ 0`, and let
`p > 0`. In the experiment where uniform `(a, x)` is hidden in one copy of `U_a|x⟩` and a computationally
unbounded adversary outputs a list `L` of at most `p` distinct pairs — any measurement, i.e. a POVM
`{M_L}` supported on lists with `|L| ≤ p` — the winning probability `Pr[(a, x) ∈ L]` is at most
`(1 + (p − 1)ε)/2^k`. -/
theorem lemma_5_3 {k n : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : OverlapLE U ε) (p : ℕ) (hp : 0 < p)
    (M : Finset (Pairs k n) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ) (hM : IsPOVM M)
    (hMp : ∀ L : Finset (Pairs k n), p < L.card → M L = 0) :
    listWinProb U M ≤ (1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k := by sorry

end QTimeLock
