-- Prove2me | Theorems.hex_f4.hex_34.Thm_ParetoTiers_lemma_1
-- name    : ParetoTiers.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:05.73859+00:00
-- url     : https://prove2.me/theorems/f43437da-15c9-5ff3-92f9-bf4a8b0f6868
-- title:
--   Lemma 1 — Axioms 1–3 imply Axiom 3* with κ ≡ 1
-- statement:
--   If a feasible set $\mathcal F$ with the standing assumptions satisfies Axioms 1, 2 and 3, then Axiom 3\* holds with $\kappa\equiv1$: (i) for every bounded nondecreasing $h:[0,1]\to\mathbb R$ with $\int_0^1h<0$ there are $\varepsilon_n\downarrow0$ and $F_n\in\mathcal F$ with $\int_0^1\big|(F_n^{-1}(u)-Q_0)/\varepsilon_n-h(u)\big|\,du\to0$, and (ii) $G^{-1}(1)>G^{-1}(0)$.
--
--   Differences from the source:
--   - reading: ε_n ↓ 0 (Axiom 3*(i)) → ε n > 0 for all n, StrictAnti ε, ε → 0; reason: the usual meaning of ↓ 0; every positive null sequence has a strictly decreasing subsequence along which the L¹ convergence persists, so the reading is equivalent to ε_n > 0, ε_n → 0
--   - encoding: bounded nondecreasing h : [0,1] → ℝ → h : ℝ → ℝ with MonotoneOn h [0,1]; reason: a function nondecreasing on [0,1] is bounded by h(0) and h(1), so boundedness is implied; values outside [0,1] never enter the integrals
--   - encoding: sequences {(ε_n, F_n)}_{n=1}^∞ → sequences indexed by ℕ from 0; reason: Lean convention; reindexing
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Lemma 1, Appendix B.2, p. 40

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms

namespace ParetoTiers

open MeasureTheory

/-- **Lemma 1** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Lemma 1, Appendix B.2, p. 40, PDF 41). Suppose Axioms 1 to 3 hold. Then
Axiom 3* is satisfied by choosing `κ ≡ 1`.

**Formalization Note.** The conclusion is `Axiom3StarWith T 𝓕 (fun _ => 1)`: both condition (i)
(with the absolute value inside the integral and `ε_n > 0` strictly decreasing to `0`) and
condition (ii) `G⁻¹(1)/1 > G⁻¹(0)/1` for the constant function `κ ≡ 1`. Axioms 1, 2 and 3 are all
assumed, with the standing assumptions `IsFeasibleSet`. -/
theorem lemma_1 (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (hA1 : Axiom1 𝓕) (hA2 : Axiom2 𝓕) (hA3 : Axiom3 𝓕) :
    Axiom3StarWith T 𝓕 (fun _ => 1) := by sorry

end ParetoTiers
