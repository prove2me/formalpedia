-- Prove2me | Theorems.hex_fd.hex_4b.Thm_AutobiddingGSP_Approximation_lemma_8_4
-- name    : AutobiddingGSP.Approximation.lemma_8_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-10T06:28:48.681121+00:00
-- url     : https://prove2.me/theorems/fd4b8733-5fe7-4682-b497-6d411027d6b8
-- title:
--   Lemma 8.4 — low ROI input bids force α_v ≥ a^64
-- statement:
--   Fix $0\le\gamma<1$, $a=\lceil2/(1-\gamma)\rceil$, $c=a^{128}$, a well-formed Pure-Circuit instance with forward span at most five, the auction of §8.1, and any γ-approximate ABE-R $(\alpha,\pi)$ of it. For an occupied level $\ell$ with output bidder $v$: if every input bid at this level is at most $a^{60}c^\ell$, then $\alpha_v\ge a^{64}$ and $x[v]=1$.
--
--   Differences from the source:
--   - reading: the given Bounded-Forward-Span Pure-Circuit(5) instance → a PCInstance with WF (including outputs distinct from inputs) and FwdSpanLE 5; reason: the convention of §8.2 p. 39
--   - encoding: an occupied level ℓ and its output bidder v; input bids at this level → an entry (ℓ, v, inputs, θ) of roiLevels C; the input bid of u is α_u · a^θ c^ℓ with c = a^128; reason: the construction's level table, p. 36
--   - encoding: bidders v ∈ V and the two guards → bidders 0..n−1 for the vertices, guards last; a = paramA γ as a hypothesis a = ⌈2/(1−γ)⌉; reason: Lean indexing
-- source:
--   Hansen, Li and Nie (2026), Complexity of Autobidding Equilibria in GSP Sponsored Shopping, arXiv:2610.13716 [arXiv version unverified; supplied PDF revision created 2026-11-03, SHA256 40ce53fb39e7897580c44ffab04f7611388d8afc4c26ee7118de76bd21b73c8f], Lemma 8.4, p. 40 (PDF 40)

import Mathlib
import Definitions.hex_e1.hex_17.Def_AutobiddingGSP_Approximation_Model
import Definitions.hex_7a.hex_52.Def_AutobiddingGSP_Approximation_Search
import Definitions.hex_df.hex_9b.Def_AutobiddingGSP_Approximation_PureCircuit
import Definitions.hex_16.hex_fd.Def_AutobiddingGSP_Approximation_HardnessAuctions

namespace AutobiddingGSP.Approximation

/-- **Lemma 8.4 (Low input bids)** (Hansen, Li and Nie, *Complexity of Autobidding Equilibria in GSP Sponsored Shopping*, arXiv:2610.13716 [arXiv version unverified; supplied PDF SHA256 40ce53fb…c73c8f], p. 40 (PDF 40)). Fix `0 ≤ γ < 1`,
`a = ⌈2/(1 − γ)⌉`, `c = a^128`, a Bounded-Forward-Span Pure-Circuit(5) instance, the auction of
§8.1 built from it and any γ-approximate ABE-R `(α, π)` of that auction. Fix an occupied level
`ℓ`, and let `v` be its output bidder. If every input bid at this level is at most `a^60 c^ℓ`, then
`α_v ≥ a^64`, and hence `x[v] = 1`.

**Formalization Note** The occupied level is an entry `(ℓ, v, inputs, θ)` of `roiLevels C`; the
input bid of an input bidder `u` is `α_u · a^θ c^ℓ`. -/
theorem lemma_8_4 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (a : ℕ) (ha : a = paramA γ)
    (C : PCInstance) (hC : C.WF) (hspan : C.FwdSpanLE 5)
    (α : Fin (roiAuction a C).n → ℝ) (π : (roiAuction a C).Alloc → ℝ)
    (heq : (roiAuction a C).IsApproxABER γ α π)
    (e : ℕ × ℕ × List ℕ × ℕ) (he : e ∈ roiLevels C)
    (hlow : ∀ u ∈ e.2.2.1,
      (roiAuction a C).alphaAt α u * ((a : ℝ) ^ e.2.2.2 * ((a : ℝ) ^ 128) ^ e.1) ≤
        (a : ℝ) ^ 60 * ((a : ℝ) ^ 128) ^ e.1) :
    (a : ℝ) ^ 64 ≤ (roiAuction a C).alphaAt α e.2.1 ∧
      roiDecode a ((roiAuction a C).alphaAt α) e.2.1 = Tri.one := by sorry

end AutobiddingGSP.Approximation
