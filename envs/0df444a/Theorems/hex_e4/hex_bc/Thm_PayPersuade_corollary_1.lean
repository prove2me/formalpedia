-- Prove2me | Theorems.hex_e4.hex_bc.Thm_PayPersuade_corollary_1
-- name    : PayPersuade.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:56.011347+00:00
-- url     : https://prove2.me/theorems/e4bcf358-fd3c-586e-9411-c64327c8e91f
-- title:
--   Corollary 1 — E(k) is convex and increasing in k
-- statement:
--   Suppose full information is strictly optimal for Receiver (the standing assumption under which E(μ) is defined). For every transfer cost k > 0, E(k) is convex: tμ + (1−t)μ′ ∈ E(k) for μ, μ′ ∈ E(k) and t ∈ [0, 1]. And E(k′) ⊆ E(k) whenever 0 < k′ < k.
--
--   Differences from the source:
--   - encoding: E(μ) uses a Borel Sender-preferred selection a*(δ_θ, 0) and min over a′ → E(μ) = (E_μ[max{v(a,θ) : a ∈ argmax u(·,θ)}] − max_{a′} E_μ v(a′,θ)) / (E_μ max_a u − max_a E_μ u); reason: the selection enters only through v(a*(δ_θ,0), θ), which is this maximum; the minimum over a′ of a difference of expectations is this difference of maxima
--   - encoding: |supp μ| ≥ 2 → μ is not a point mass; reason: same sets of beliefs
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Corollary 1, p. 19

import Definitions.hex_01.hex_6b.Def_PayPersuade_Uniform

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Corollary 1 (arXiv:2503.06007v6, p. 19). Suppose full information is strictly optimal for
Receiver. Then `E(k)` is convex for every transfer cost `k > 0`, and `E(k') ⊆ E(k)` whenever
`0 < k' < k`. -/
theorem corollary_1 {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (E : Env Θ A Unit) (hFI : E.FullInfoStrictlyOptimal) :
    (∀ k : ℝ, 0 < k → ∀ μ ∈ E.effectivenessRegion k, ∀ μ' ∈ E.effectivenessRegion k,
      ∀ t : unitInterval, mixBelief t μ μ' ∈ E.effectivenessRegion k) ∧
    ∀ k' k : ℝ, 0 < k' → k' < k → E.effectivenessRegion k' ⊆ E.effectivenessRegion k := by sorry

end PayPersuade
