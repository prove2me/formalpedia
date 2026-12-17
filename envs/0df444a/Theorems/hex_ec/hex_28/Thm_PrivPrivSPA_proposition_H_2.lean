-- Prove2me | Theorems.hex_ec.hex_28.Thm_PrivPrivSPA_proposition_H_2
-- name    : PrivPrivSPA.proposition_H_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:15:17.749405+00:00
-- url     : https://prove2.me/theorems/ec28a99c-3057-566e-9c10-be64e6044767
-- title:
--   Proposition H.2 — maximum revenue with zero bidders' surplus under general information
-- statement:
--   If $\max_jv_j$ is nondegenerate, there are an information structure $I$ and an equilibrium $\sigma$ that is efficient with $\mathrm{Rev}(I,\sigma)=\overline{\mathrm{WEL}}$ and $\mathrm{BS}(I,\sigma)=0$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Proposition H.2, p. 53

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Proposition H.2, p. 53.

Maximum revenue with zero bidders' surplus under general information (Proposition H.2). If
`max_i v_i` is nondegenerate, there are an information structure and an equilibrium that is
efficient with `Rev(I,σ) = WEL̄` and `BS(I,σ) = 0`.

**Formalization Note.** General (possibly correlated) information structures; the equilibrium
is in the model's restricted class `Σ_i`. -/
theorem proposition_H_2 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsBNE σ ∧ I.IsEfficient σ ∧ I.revenue σ = P.welMax ∧ I.surplus σ = 0 := by sorry

end PrivPrivSPA
