-- Prove2me | Theorems.hex_f4.hex_4d.Thm_PrivPrivSPA_theorem_4_1
-- name    : PrivPrivSPA.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:12:23.146608+00:00
-- url     : https://prove2.me/theorems/f44d0115-76b7-5952-972f-b5c5811c6e5b
-- title:
--   Theorem 4.1 — no private private structure gives bidders the whole efficient welfare
-- statement:
--   If some $v\in\mathrm{supp}(\lambda)$ has two bidders with different values, then for every private private information structure $I$ and every efficient equilibrium $\sigma$, $\mathrm{BS}(I,\sigma)\ne\overline{\mathrm{WEL}}$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Theorem 4.1, p. 21

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Theorem 4.1, p. 21.

No private private structure gives bidders the whole efficient welfare (Theorem 4.1). If
some value profile in `supp(λ)` has two bidders with different values, then for every private
private information structure `I` (any measurable signal spaces) and every efficient
equilibrium `σ`, `BS(I,σ) ≠ WEL̄`.

**Formalization Note.** The structure and the (mixed) equilibrium are universally quantified;
signal spaces are arbitrary measurable spaces in `Type`. -/
theorem theorem_4_1 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N)
    (hP : ∃ v ∈ P.pmf.support, ∃ i j, v i ≠ v j)
    (S : Fin N → Type) [∀ i, MeasurableSpace (S i)] (I : InfoStructure P S)
    (hI : I.IsPrivatePrivate) (σ : (i : Fin N) → MixedStrategy (S i)) (hσ : I.IsBNE σ)
    (heff : I.IsEfficient σ) :
    I.surplus σ ≠ P.welMax := by sorry

end PrivPrivSPA
