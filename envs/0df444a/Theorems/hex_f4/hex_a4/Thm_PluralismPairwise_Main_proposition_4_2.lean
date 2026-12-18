-- Prove2me | Theorems.hex_f4.hex_a4.Thm_PluralismPairwise_Main_proposition_4_2
-- name    : PluralismPairwise.Main.proposition_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:36.100399+00:00
-- url     : https://prove2.me/theorems/f4a459b0-8e2d-5128-8428-e6f025b47a6e
-- title:
--   Proposition 4.2 — every pointwise linear maximizer is aggregate-optimal
-- statement:
--   For every finite nonempty task, feature map, real weight vector, and deterministic rule that selects a maximizer of the weighted feature score at each input, that rule maximizes the aggregate utility of the corresponding linear priority model over all rules.
--
--   Differences from the source:
--   - generalization: the source quantifies over $\omega^*\in\Omega$ → Lean allows every real weight vector; reason: pointwise-to-global optimality uses no simplex property and covers the source class
--   - encoding: the source writes one tie-broken rule $F_{\omega^*}$ → Lean quantifies over every selection of a pointwise maximizer; reason: this makes the unspecified tie-breaking explicit without excluding any source rule
--   - generalization: the source feature map takes values in $[0,1]^d$ → Lean allows every real-valued feature map; reason: pointwise-to-global optimality never uses the bounds, and every source feature map is an instance
--   - encoding: Definition 4.1 divides by $|X|$ → Lean binds a nonempty input type; reason: this excludes only the undefined empty-task average
-- source:
--   arXiv:2607.02672v2, Proposition 4.2, p. 22 (PDF 23)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Proposition 4.2, p. 22 (PDF 23), generalized from simplex
weights to every real weight vector. -/
theorem proposition_4_2 {X : Type*} [Fintype X] [Nonempty X]
    {Y : X → Type*} [∀ x, Fintype (Y x)] {d : ℕ} (psi : (x : X) → Y x → Fin d → ℝ)
    (w : Fin d → ℝ) (Fhat : Rule X Y) (hselect : IsLinearSelection Fhat w psi) :
    Fhat ∈ argMaxOn Set.univ (aggregateUtility (linearPriorityModel psi w)) := by sorry

end PluralismPairwise.Main
