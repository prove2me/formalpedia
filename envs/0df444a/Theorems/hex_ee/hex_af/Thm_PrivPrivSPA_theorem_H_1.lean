-- Prove2me | Theorems.hex_ee.hex_af.Thm_PrivPrivSPA_theorem_H_1
-- name    : PrivPrivSPA.theorem_H_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:16:05.807476+00:00
-- url     : https://prove2.me/theorems/eeafef82-f51c-5c04-bf57-dc7bf0bf87cf
-- title:
--   Theorem H.1 (corrected: unrestricted strategies; the vertex (WEL̄, 0) needs a condition) — every point of the trapezoid is an equilibrium outcome
-- statement:
--   For every $(R,B)\in\mathbb R_+^2$ with $\underline{\mathrm{WEL}}\le R+B\le\overline{\mathrm{WEL}}$ there are an information structure $I$ and an equilibrium $\sigma$ over all strategies into $[0,\bar v]$ with $\mathrm{Rev}(I,\sigma)=R$ and $\mathrm{BS}(I,\sigma)=B$, provided that when $R=\overline{\mathrm{WEL}}$ the maximum $\max_iv_i$ is nondegenerate, or every support profile has at least two highest-value bidders, or some support profile has maximum below $\bar v$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - correction: equilibrium in the model's class Σ_i (bid restriction of p. 9) → IsBNEUnrestricted: equilibrium over all strategies into [0, vbar]; reason: the construction (Propositions H.4/H.5, pp. 57–59, used for the lower edge) makes the lowest-value bidder bid v̄, sure to exceed her value when her posterior lies below v̄; under the restriction the claim is false (DISPROOF.md: λ uniform on {(1,0),(0,1)}, where no restricted equilibrium has welfare WEL̲ = 0)
--   - correction: every (R, B) ≥ 0 with WEL̲ ≤ R + B ≤ WEL̄ → added premise hA: R = WEL̄ → max_i v_i nondegenerate, or every support profile has ≥ 2 maximizers, or some support profile has max < v̄; reason: excluded exactly: R = WEL̄ (so B = 0) when max_i v_i ≡ v̄ on supp λ and some support profile has a unique maximizer; there bids ≤ v̄ and Rev = v̄ force secmax(b) = v̄ a.s., ties at v̄ and an inefficient tie-break (DISPROOF.md: λ uniform on {(1,0),(0,1)}); in the other cases the vertex is attained (Proposition H.2 or the constructions in DISPROOF.md)
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Theorem H.1, p. 52

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Theorem H.1, p. 52.

The trapezoid of outcomes under general information (Theorem H.1, corrected: strategies
need not obey the bid restriction, and the vertex `(WEL̄, 0)` needs a condition). For every
`(R, B) ≥ 0` with `WEL̲ ≤ R + B ≤ WEL̄` there are an information structure and an equilibrium over
all strategies into `[0, v̄]` with `Rev(I,σ) = R` and `BS(I,σ) = B`, provided that when
`R = WEL̄` the maximum `max_i v_i` is nondegenerate, or every support profile has at least two
highest-value bidders, or some support profile has maximum below `v̄`.

**Formalization Note.** (a) The lower edge rests on Propositions H.4/H.5, which need strategies
outside the p. 9 class; the statement uses `IsBNEUnrestricted`. (b) The premise `hA` excludes
exactly `R = WEL̄` for priors with `max_i v_i ≡ v̄` on the support and a support profile with a
unique highest value; there `Rev = WEL̄` forces ties at `v̄` and uniform tie-breaking loses
efficiency (`DISPROOF.md`: `λ` uniform on `{(1,0),(0,1)}`). In every other case `(WEL̄, 0)` is
attained (Proposition H.2, or the constructions recorded in `DISPROOF.md`). -/
theorem theorem_H_1 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hlo : P.welMin ≤ R + B) (hhi : R + B ≤ P.welMax)
    (hA : R = P.welMax → P.MaxNondegenerate ∨ (∀ v ∈ P.pmf.support, 2 ≤ numMax v) ∨
      ∃ v ∈ P.pmf.support, maxv v < P.vbar) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsBNEUnrestricted σ ∧ I.revenue σ = R ∧ I.surplus σ = B := by sorry

end PrivPrivSPA
