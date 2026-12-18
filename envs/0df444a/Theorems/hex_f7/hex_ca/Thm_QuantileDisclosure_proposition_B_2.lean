-- Prove2me | Theorems.hex_f7.hex_ca.Thm_QuantileDisclosure_proposition_B_2
-- name    : QuantileDisclosure.proposition_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:49.073854+00:00
-- url     : https://prove2.me/theorems/f7ca6e9f-038e-5252-a91d-73bc190c274a
-- title:
--   Proposition B.2 (corrected: H_sand and terminal threshold) — sandwich lower bounds
-- statement:
--   Rdd over $\mathcal H_{sand}$ is at least Rqd over K-quantile policies. Every profile also satisfies the displayed max-over-bins, supremum-over-$c$ lower bound, with $Q_{K+1}=1$.
--
--   Differences from the source:
--   - reading: the sandwich inequalities hold for all $c\in[0,1]$ → they hold for some $c\in[0,1]$; reason: the literal all-$c$ class is empty
--   - correction: $Q_{K+1}$ is used but undefined → $Q_{K+1}=1$; reason: this matches the K=1 value in Table 2 and the terminal construction
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
--   - encoding: the printed (non-unique) K-Quantile Partition kernel conditions → the comonotone generalized-inverse policy (uniform u, omega = F^{-1}(u), signal = bin of u); reason: the construction every proof uses; well defined at atoms, where the printed conditions are not unique
--   - encoding: real ratios Opt/Rev (or E_F h / E_G h) with an implicit zero convention → ratios in [0,infinity] with 0/0 = 0; reason: zero instances have numerator and denominator both zero and do not affect any supremum or infimum here
-- source:
--   arXiv:2602.01066v1, Proposition B.2, pp. 38-39 (PDF 38-39)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Proposition B.2 (pp. 38--39), with `H_sand` existential in `c` and
`Q_{K+1}=1` in the last-bin term. -/
theorem proposition_B_2 (K : ℕ) (hK : 0 < K) :
    rqd (KQuantilePolicies K hK) ≤ rdd (KQuantilePolicies K hK) Hsand ∧
    ∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
      IsKQuantilePolicy hK Q Φ →
      ENNReal.ofReal (sandLowerBound K Q) ≤ gamma Φ Hsand := by sorry

end QuantileDisclosure
