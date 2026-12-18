-- Prove2me | Theorems.hex_fa.hex_cc.Thm_QuantileDisclosure_proposition_A_1
-- name    : QuantileDisclosure.proposition_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:45.462606+00:00
-- url     : https://prove2.me/theorems/facce775-518d-58fa-bc6d-19f6e1a8db9f
-- title:
--   Proposition A.1 — full and no information under CMRS
-- statement:
--   Under CMRS, full information attains Opt and no information earns at least half of Opt. The factor two is epsilon-tight.
--
--   Differences from the source:
--   - encoding: factor two is tight → for every $\varepsilon\in(0,1)$ some instance has factor at least $2/(1+\varepsilon)$; reason: explicit quantifiers for tightness
--   - reading: Assumption 2 (CMRS): v increasing in quality with the printed ratio of type-derivatives equal to tau(omega1)/tau(omega2) → v non-decreasing in quality, differentiable in type on [0,1], and dv/dtheta(theta,omega1)*tau(omega2) = dv/dtheta(theta,omega2)*tau(omega1) for some tau not identically zero (IsCMRS); reason: the paper calls theta*omega and theta(1-omega)+omega CMRS (pp. 32, 36), which are constant in quality at a boundary type and have zero type-derivatives where the printed ratio is undefined; the cross-multiplied form is the separability the proof of Lemma A.3 uses
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
-- source:
--   arXiv:2602.01066v1, Proposition A.1, p. 32 (PDF 32)

import Definitions.hex_24.hex_7e.Def_QuantileDisclosure_Cmrs

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Proposition A.1 (p. 32), including tightness. -/
theorem proposition_A_1 :
    (∀ (v : Valuation), IsCMRS v →
      ∀ (F D : ProbabilityMeasure Quality) (Sfi Sni : SignalingScheme F),
        IsFullInformation Sfi → IsNoInformation Sni →
        schemeRevenue v D Sfi = optimalRevenue v F D ∧
          optimalRevenue v F D ≤ 2 * schemeRevenue v D Sni) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (v : Valuation) (F D : ProbabilityMeasure Quality) (Sni : SignalingScheme F),
        IsCMRS v ∧ IsNoInformation Sni ∧
        ENNReal.ofReal (2 / (1 + ε)) * schemeRevenue v D Sni ≤ optimalRevenue v F D := by sorry

end QuantileDisclosure
