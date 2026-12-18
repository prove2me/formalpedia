-- Prove2me | Theorems.hex_ed.hex_50.Thm_QuantileDisclosure_theorem_3_1
-- name    : QuantileDisclosure.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:15.841902+00:00
-- url     : https://prove2.me/theorems/ed504e2d-f73d-5643-bdaf-a1736ba65b91
-- title:
--   Theorem 3.1 (corrected: domain of lambda) — optimal robust quantile partition
-- statement:
--   For every $K\ge1$, there is a unique $\Gamma^*_K>1$ with $\Lambda_K(\Gamma^*_K)=1$. Rqd over K-quantile policies equals $\Gamma^*_K$; the backward recursion gives a valid attaining profile, and it is the unique optimal profile.
--
--   Differences from the source:
--   - correction: $\lambda_\Gamma$ declared only for $z\in[0,1]$ → the same formula on $z\ge0$; reason: $\Lambda_K$ is iterated beyond one
--   - generalization: the profile is characterized by the recursion → the attaining profile is explicitly unique; reason: equality in the recursion chain forces uniqueness
--   - encoding: printed quantile kernel conditions → the comonotone generalized-inverse policy; reason: the printed conditions are not unique at atoms
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
--   - encoding: real ratios Opt/Rev (or E_F h / E_G h) with an implicit zero convention → ratios in [0,infinity] with 0/0 = 0; reason: zero instances have numerator and denominator both zero and do not affect any supremum or infimum here
-- source:
--   arXiv:2602.01066v1, Theorem 3.1, pp. 10-11 (PDF 10-11)

import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Theorem 3.1 (pp. 10--11). -/
theorem theorem_3_1 (K : ℕ) (hK : 0 < K) :
    ∃ (Γ : ℝ) (Q : Fin (K + 1) → ℝ),
      IsGammaStar K Γ ∧
      (∀ Γ' : ℝ, IsGammaStar K Γ' → Γ' = Γ) ∧
      IsOptimalProfile K Γ Q ∧
      rqd (KQuantilePolicies K hK) = ENNReal.ofReal Γ ∧
      (∃ Φ : DisclosurePolicy,
        IsKQuantilePolicy hK Q Φ ∧ worstCaseRatio Φ = ENNReal.ofReal Γ) ∧
      ∀ (Q' : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q' Φ →
        worstCaseRatio Φ = rqd (KQuantilePolicies K hK) → Q' = Q := by sorry

end QuantileDisclosure
