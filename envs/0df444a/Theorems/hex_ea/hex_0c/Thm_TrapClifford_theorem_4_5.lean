-- Prove2me | Theorems.hex_ea.hex_0c.Thm_TrapClifford_theorem_4_5
-- name    : TrapClifford.theorem_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:20.560995+00:00
-- url     : https://prove2.me/theorems/ea0c8711-4fda-535f-a874-2f05e506ff76
-- title:
--   Theorem 4.5 — worst-case determinant from average-case determinant algorithms
-- statement:
--   Let $\mathbb F_q$ be a fixed finite field, $\varepsilon>0$, and $s_{q,n}=1-\prod_{j=1}^n(1-q^{-j})$ (the probability that a uniform $n\times n$ matrix is singular). Assume the (nonuniform) strong (dual) ring-LPN assumption. Let $A:\mathbb F_q^{n\times n}\to\mathbb F_q$ be a randomized polynomial-time algorithm running in time $T(n)$ such that, for every sufficiently large $n$,
--   $$\Pr_{B\leftarrow\mathrm{Unif}(\mathbb F_q^{n\times n})}[A(B)=\det B]\ \ge\ \begin{cases}s_{2,n}+\varepsilon,&q=2,\\(1+s_{q,n})/2+\varepsilon,&q>2.\end{cases}$$
--   Then there is an algorithm that, for any $A\in\mathbb F_q^{n\times n}$, computes $\det A$ with high probability, in time $\tilde O(T(n))$. For $q>2$ it also suffices that $A$ succeeds with probability at least $1/2+\varepsilon$ on uniform $\mathrm{GL}(n,\mathbb F_q)$.
--
--   The three cases are stated separately: $q=2$; $q>2$ with the all-matrix promise; and $q>2$ with the $\mathrm{GL}$ promise.
--
--   Differences from the source:
--   - reading: the strong (dual) ring-LPN assumption, nonuniform variant (footnote 6) → NonuniformStrongLPN: Conjecture 2.5 against quantum algorithms that also receive an arbitrary classical advice string depending on n; reason: footnote 6; classical advice is the variant used to hard-wire the worst-case input
--   - reading: a randomized polynomial-time algorithm running in time T(n) → a word-RAM machine that halts within T(n) steps on every valid input of size parameter n and every random tape, with T(n) ≤ (n+2)^k; reason: footnote 2's machine model; 'running in time T(n)' is a worst-case bound
--   - reading: the constructed algorithm runs in time Õ(T(n)) → it halts within C·T(n)·log₂(n+2)^K steps on every valid input and every random tape, for n ≥ N; reason: worst-case reading of the running time; the success probability is over the same truncated runs
--   - reading: with high probability → for every c, success probability ≥ 1 − n^{−c} for all n ≥ N (the algorithm and constants may depend on c); reason: the proofs repeat O(log n/ε) trials with Freivalds' test; the paper does not define the term
--   - encoding: inputs and outputs of algorithms (matrices, tableaux, circuits) → word lists: [n] followed by matrix entries row by row (field codes), tableau bits, or the word encoding of a circuit; reason: the paper fixes no encoding
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 23, Theorem 4.5

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored
import Definitions.hex_93.hex_e7.Def_TrapClifford_Auth_QAS
import Definitions.hex_ce.hex_cc.Def_TrapClifford_Reduce_Defs

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Theorem 4.5** (Hhan–Lee, arXiv:2610.01848v1, p. 23). Let `F_q` be a fixed finite field,
`ε > 0`, `s_{q,n} = 1 − ∏_{j=1}^n (1 − q^{−j})`. Assume the (nonuniform, footnote 6) strong (dual)
ring-LPN assumption. Let `A : F_q^{n×n} → F_q` be a randomized polynomial-time algorithm running in
time `T(n)` such that, for every sufficiently large `n`, `Pr_{B ← Unif(F_q^{n×n})}[A(B) = det B]`
is at least `s_{2,n} + ε` (`q = 2`) or `(1 + s_{q,n})/2 + ε` (`q > 2`). Then there is an algorithm
that, for any `A ∈ F_q^{n×n}`, computes `det A` with high probability in time `Õ(T(n))`. For
`q > 2` it also suffices that `A` succeeds with probability at least `1/2 + ε` on uniform
`GL(n, F_q)`. -/
theorem theorem_4_5 (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ) (hε : 0 < ε)
    (hLPN : NonuniformStrongLPN F) (A : Machine) (T : ℕ → ℕ)
    (hA : PolyTimeAlg A (fun n => {x | ∃ B : Matrix (Fin n) (Fin n) F, x = n :: encMat B}) T) :
    let s : ℕ → ℕ → ℝ := fun q n => 1 - ∏ j ∈ Finset.Icc 1 n, (1 - ((q : ℝ) ^ j)⁻¹)
    let succAll : ℕ → ℝ := fun n =>
      (∑ B : Matrix (Fin n) (Fin n) F,
        (A.probWithin n (n :: encMat B) (T n) (· = [fcode B.det])).toReal) /
        (Fintype.card F : ℝ) ^ (n * n)
    let succGL : ℕ → ℝ := fun n => (open Classical in
      (∑ B : Matrix (Fin n) (Fin n) F, if IsUnit B.det then
        (A.probWithin n (n :: encMat B) (T n) (· = [fcode B.det])).toReal else 0) /
        (Nat.card (glMat F n) : ℝ))
    let worstCase : Prop := ∀ c : ℕ, ∃ (A' : Machine) (C K N : ℕ), ∀ n ≥ N,
      ∀ M : Matrix (Fin n) (Fin n) F,
        A'.HaltsWithin n (n :: encMat M) ⌊(C : ℝ) * T n * polylog K n⌋₊ ∧
        1 - 1 / (n : ℝ) ^ c ≤ (A'.probWithin n (n :: encMat M) ⌊(C : ℝ) * T n * polylog K n⌋₊
          (· = [fcode M.det])).toReal
    (Fintype.card F = 2 → (∃ N : ℕ, ∀ n ≥ N, s 2 n + ε ≤ succAll n) → worstCase) ∧
    (2 < Fintype.card F →
      (∃ N : ℕ, ∀ n ≥ N, (1 + s (Fintype.card F) n) / 2 + ε ≤ succAll n) → worstCase) ∧
    (2 < Fintype.card F → (∃ N : ℕ, ∀ n ≥ N, 1 / 2 + ε ≤ succGL n) → worstCase) := by sorry

end TrapClifford
