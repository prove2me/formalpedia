-- Prove2me | Theorems.hex_eb.hex_5e.Thm_QuantileDisclosure_proposition_A_2
-- name    : QuantileDisclosure.proposition_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:18.826209+00:00
-- url     : https://prove2.me/theorems/eb5e4dab-b857-51cd-9036-f09f48555e1e
-- title:
--   Proposition A.2 — a 2.73 single-crossing gap
-- statement:
--   There exists a nonnegative valuation, strictly increasing in quality, non-decreasing in type and with strictly increasing differences (Assumption 3), and quality and type laws for which Opt is at least $2.73$ times no-information revenue.
--
--   Differences from the source:
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
-- source:
--   arXiv:2602.01066v1, Proposition A.2, p. 32 (PDF 32)

import Definitions.hex_24.hex_7e.Def_QuantileDisclosure_Cmrs

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Proposition A.2 (p. 32).  The theorem retains Assumption 3 and the
constant `2.73`; the invalid printed witness is not encoded. -/
theorem proposition_A_2 :
    ∃ (v : Valuation) (F D : ProbabilityMeasure Quality) (Sni : SignalingScheme F),
      IsSingleCrossing v ∧ IsNoInformation Sni ∧
      ENNReal.ofReal 2.73 * schemeRevenue v D Sni ≤ optimalRevenue v F D := by sorry

end QuantileDisclosure
