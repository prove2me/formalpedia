-- Prove2me | Theorems.hex_f3.hex_28.Thm_ContractMechDesigner_theorem_4_2
-- name    : ContractMechDesigner.theorem_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:46.882133+00:00
-- url     : https://prove2.me/theorems/f3280fd7-a756-5d2b-ba66-cafec0eb9916
-- title:
--   Theorem 4.2 (corrected: $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$) — tight PoDM in $[e,3.033]$, tight PoA $e^2$, PoDM $e$ for one agent (MHR)
-- statement:
--   For every $n\ge1$ and every instance whose agents share the expected reward $r$ and an MHR contribution law $F$ (Assumption 2.3): $U_{\mathrm{sb}}\le3.033\,U^*$, $U_{\mathrm{fb}}\le e^2U^*$, and $U_{\mathrm{sb}}\le e\,U^*$ when $n=1$. For every $\varepsilon>0$ there are such instances with $U_{\mathrm{sb}}\ge(e-\varepsilon)U^*$, with $U_{\mathrm{fb}}\ge(e^2-\varepsilon)U^*$, and with $n=1$ and $U_{\mathrm{sb}}\ge(e-\varepsilon)U^*$.
--
--   Differences from the source:
--   - reading: 'tight' (footnote 15) → an upper bound for every admissible instance and every $n$, plus an attainment/approach clause; reason: footnote 15 defines tightness this way
--   - encoding: ratio bound PoDM $\le3.033$, PoA $\le e^2$ → multiplicative inequality between the benchmark and the payoff; reason: $x/0=0$ in Lean; the multiplicative form is the ratio bound whenever the payoff is positive, which it is under Assumption 2.3
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
--   - encoding: $U^*=\max_t U(t)$ → `optimalPayoff` = supremum of $U(t)$ over $t\in\mathbb R^m_+$; reason: the supremum is the maximum when attained (Theorem 3.1); no instance changes
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.2, p. 19 (PDF 20); proof §C.4, pp. 42–46 (PDF 43–47)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 4.2, p. 19 (PDF 20); proof in §C.4, pp. 42–46 (PDF 43–47): for agents with
identical expected rewards `r` and MHR contribution law `F`, the tight PoDM is in `[e, 3.033]` and
the tight PoA is `e^2`; if `n = 1` the tight PoDM is `e`.

**Formalization Note.** Ratios are multiplicative: for every `n ≥ 1` and admissible MHR `F`,
`U_sb ≤ 3.033 U*`, `U_fb ≤ e^2 U*`, and `U_sb ≤ e U*` when `n = 1`; for every `ε > 0` some admissible
MHR instance has `U_sb ≥ (e − ε) U*`, some has `U_fb ≥ (e^2 − ε) U*`, and some with `n = 1` has
`U_sb ≥ (e − ε) U*`. The constant `3.033` is the page's (it rests on Table 3, p. 45). -/
theorem theorem_4_2 :
    (∀ {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      secondBest μ n ≤ 3.033 * optimalPayoff I ∧ firstBest μ n ≤ Real.exp 2 * optimalPayoff I ∧
        (n = 1 → secondBest μ n ≤ Real.exp 1 * optimalPayoff I)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * optimalPayoff I ≤ secondBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 2 - ε) * optimalPayoff I ≤ firstBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        n = 1 ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * optimalPayoff I ≤ secondBest μ n) := by sorry

end ContractMechDesigner
