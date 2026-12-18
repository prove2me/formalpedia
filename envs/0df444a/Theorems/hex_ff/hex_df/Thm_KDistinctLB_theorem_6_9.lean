-- Prove2me | Theorems.hex_ff.hex_df.Thm_KDistinctLB_theorem_6_9
-- name    : KDistinctLB.theorem_6_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:14.792921+00:00
-- url     : https://prove2.me/theorems/ffdf71a2-a359-5750-8659-bb652f022ef3
-- title:
--   Theorem 6.9 — Element Distinctness query gain: $\|\Upsilon^+_2\psi_t\|=\|\Upsilon^+_2\psi'_t\|=O(t^{3/2}/n)$
-- statement:
--   There is an absolute constant $C$ such that, for $M_2$ the collection of highlighted partitions of $[n]$ with one highlighted pair and all other blocks singletons (uniformly distributed, relaxed setting), every algorithm and every $t$,
--   $$\|\Upsilon^+_2\psi_t\|=\|\Upsilon^+_2\psi'_t\|\le C\,\frac{t^{3/2}}{n} .$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - encoding: M₂ = all highlighted partitions with a highlighted pair and singletons → the orbit of any such highlighted partition h; reason: the orbit is exactly this set
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 39, Theorem 6.9

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

universe u v w

namespace KDistinctLB

/-- **Theorem 6.9** (Element Distinctness, Query Gain; arXiv:2604.05133v2, p. 39). There is an
absolute constant `C` such that, for `M₂` the collection of highlighted partitions of `[n]` with
one highlighted pair and all other blocks singletons (the orbit of any such `h`), uniformly
distributed, every algorithm and every `t`:
`‖Υ⁺_2ψ_t‖ = ‖Υ⁺_2ψ'_t‖ ≤ C t^{3/2}/n`. -/
theorem theorem_6_9 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q],
      ∀ h : HPart n, IsHighlighted h → h.2.card = 2 →
        (∀ b, blockSet h.1 b ≠ h.2 → blockSize h.1 b = 1) →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (R : Type v) [Fintype R]
        (A : QueryAlg n q W R) (t : ℕ),
        ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) (A.psi t)‖ =
            ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) (A.psi' t)‖ ∧
          ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) (A.psi t)‖ ≤
            C * (t : ℝ) ^ ((3 : ℝ) / 2) / n := by sorry

end KDistinctLB
