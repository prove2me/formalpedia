-- Prove2me | Theorems.hex_e2.hex_66.Thm_QCircuitGrowth_eq_12
-- name    : QCircuitGrowth.eq_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:14.157688+00:00
-- url     : https://prove2.me/theorems/e2663888-0797-56b8-9c60-99b76373184c
-- title:
--   Eq. (12) — discrete gate set: $C(g_k)/k\to c>0$ almost surely
-- statement:
--   Let $n\ge1$ and let $S\subseteq SU(2^n)$ be a finite nonempty gate set with $S=S^{-1}$ whose generated subgroup $\langle S\rangle$ is dense in $SU(2^n)$ (a universal gate set, e.g. Clifford and $T$ up to phases). Let $h_1,h_2,\ldots$ be independent random gates, each uniformly distributed on $S$, let $g_k=h_1h_2\cdots h_k$, and let $C(g)$ be the minimal number of gates from $S$ whose product is $g$. Then there is a constant $c>0$, depending only on $S$, such that
--
--   $$\lim_{k\to\infty}\frac{C(g_k)}{k}=c\quad\text{almost surely.}$$
--
--   Unlike the continuous case, the discrete complexity grows forever.
--
--   **Formalization Note** The statement quantifies over every probability space carrying such an i.i.d. sequence; $c$ is chosen before the probability space. $C(g_k)$ is finite ($g_k$ is a product of $k$ elements of $S$), and is converted from $\mathbb N\cup\{\infty\}$ to $\mathbb N$.
--
--   Differences from the source:
--   - generalization: n-qubit gates with 2-qubit gates drawn from a discrete universal gate set S (so n ≥ 2, S made of gates on few qubits) → hypothesis 1 ≤ n; S any finite nonempty subset of SU(2^n) with S = S⁻¹ and dense generated subgroup; reason: n = 1 and gate sets not built from embedded two-qubit gates are additional instances; the argument (Kingman, Kesten, Breuillard–Gelander) covers every dense finitely generated subgroup of SU(2^n), n ≥ 1; specializes to the source for n ≥ 2; n = 0 (SU(1) trivial, speed 0) is not a source case and is excluded
--   - reading: 'randomly applying some gates from a fixed universal gate set S (assuming S = S^{-1})'; '⟨S⟩ is a dense subgroup of SU(2^n)' → S finite nonempty, closed under inverses, Subgroup.closure S dense in SU(2^n); h_i measurable, independent, each with law uniform on S; reason: the uniform step law is the natural reading of 'randomly applying'; universality is stated in the paper as density of ⟨S⟩
--   - reading: 'there exist a constant c > 0' → ∃ c > 0 depending on n and S, chosen before the probability space and the sequence; reason: the paper's c is circuit-independent, determined by S
--   - encoding: C(g_k)/k → (C(g_k)).toNat / k with h 0 = h_1; reason: C(g_k) ≤ k is finite almost surely, so toNat changes no value; index shift only
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (12), Section IV, p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_50.hex_26.Def_QCircuitGrowth_Discrete

open MeasureTheory ProbabilityTheory Filter Topology

namespace QCircuitGrowth

/-- Eq. (12) (arXiv:2205.05668v1, p. 2). Let `n ≥ 1` and let `S ⊆ SU(2^n)` be a finite nonempty gate
set with `S = S⁻¹` generating a dense subgroup of `SU(2^n)`. There is a constant `c > 0` such that
for every i.i.d. sequence `h₁, h₂, …` uniformly distributed on `S`, the word length of
`g_k = h₁ ⋯ h_k` satisfies `C(g_k)/k → c` almost surely. -/
theorem eq_12 (n : ℕ) (hn : 1 ≤ n) (S : Finset (SUgrp n)) (hS : S.Nonempty)
    (hsymm : ∀ g ∈ S, g⁻¹ ∈ S)
    (hdense : Dense ((Subgroup.closure (S : Set (SUgrp n)) : Set (SUgrp n)))) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : ℕ → Ω → SUgrp n), (∀ i, Measurable (h i)) → iIndepFun h P →
        (∀ i, P.map (h i) = (PMF.uniformOfFinset S hS).toMeasure) →
        ∀ᵐ ω ∂P, Tendsto
          (fun k : ℕ => ((wordLength (S : Set (SUgrp n)) (walk (fun i => h i ω) k)).toNat : ℝ) / k)
          atTop (𝓝 c) := by sorry

end QCircuitGrowth
