-- Prove2me | Theorems.hex_fa.hex_5c.Thm_SelDisclosure_claim_21
-- name    : SelDisclosure.claim_21
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:04.976156+00:00
-- url     : https://prove2.me/theorems/fa5c983c-b4d6-5c9a-9872-e16ab977059d
-- title:
--   Claim 21 — the truth-leaning outcome is the unique inclusive announcement-proof outcome of 𝒢_N (corrected: Definition B.1 repaired)
-- statement:
--   **Claim 21.** In any finite-data game $\mathcal G_N$ ($N\ge1$), the unique inclusive announcement-proof equilibrium outcome is the truth-leaning equilibrium outcome: a truth-leaning equilibrium admits no credible inclusive announcement, and every equilibrium of $\mathcal G_N$ whose outcome differs from it at some type of positive prior probability admits one.
--
--   Differences from the source:
--   - correction: Definition B.1: 'Σ_{t∈T} σ̂_M(m|t) = 1 for all m ∈ M' and 'T = {t ∈ U(M) : u_σ*(t)}' (garbled) → σ̂_M(·|t) is a distribution over the feasible messages of M for each t ∈ T; T = {t ∈ U(M) : u_σ(t) ≤ v} with positive prior mass; every message of M that is sent induces posterior mean v; reason: the condition 'u_σ*(t) ≤ v' and the positive-measure requirement are supplied by the proof of Claim 20 (PDF 39: 'T = {t ∈ U(M) : u_σ*(t) ≤ v}', 'T is a set of positive measure'); the printed normalization sums over types and is not a normalization
--   - reading: an equilibrium with a different outcome → an equilibrium whose outcome differs at some type of positive prior probability; reason: types of prior probability zero cannot form a credible announcement (it needs a coalition of positive probability), and their outcome depends on beliefs at messages that are off path
--   - encoding: the truth-leaning equilibrium outcome → the outcome of any truth-leaning equilibrium (`IsTruthLeaning`); reason: truth-leaning equilibrium outcomes of finite evidence games are unique (Hart et al. 2017, cited PDF 25)
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 21, p. 38 (PDF 39)

import Mathlib
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_a2.hex_97.Def_SelDisclosure_FinHasCredibleInclusiveAnnouncement

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 21** (Gao, arXiv:2204.07191v3, Claim 21, p. 38 (PDF 39), with Definition B.1
repaired and stated with finite sums). In every finite-data game `𝒢_N` (`N ≥ 1`) the unique
inclusive announcement-proof equilibrium outcome is the truth-leaning equilibrium outcome: a
truth-leaning equilibrium admits no credible inclusive announcement, and every equilibrium of
`𝒢_N` whose outcome differs from it at some type of positive prior probability admits one. -/
theorem claim_21 {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (hN : 1 ≤ N) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ) (hσ : IsTruthLeaning G N GN σ β) :
    ¬ FinHasCredibleInclusiveAnnouncement G N GN β ∧
    ∀ (σ' : (D → ℕ) → (D → ℕ) → ℝ) (β' : (D → ℕ) → Fin J → ℝ), IsFinPBE G N GN σ' β' →
      (∃ c ∈ countTypes D N, 0 < finPrior G GN c ∧
        finTypeOutcome G N β' c ≠ finTypeOutcome G N β c) →
      FinHasCredibleInclusiveAnnouncement G N GN β' := by sorry

end SelDisclosure
