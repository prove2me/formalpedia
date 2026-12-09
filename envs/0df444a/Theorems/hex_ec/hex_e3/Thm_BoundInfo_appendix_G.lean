-- Prove2me | Theorems.hex_ec.hex_e3.Thm_BoundInfo_appendix_G
-- name    : BoundInfo.appendix_G
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:53.37171+00:00
-- url     : https://prove2.me/theorems/ece37bcd-df09-515b-b9bb-ace83cca3853
-- title:
--   Appendix G: every member of the two-parameter family has bipartite bound information
-- statement:
--   For every $0<t<\frac12$, with $d=t^2+(1-t)^2$, $\delta=t^2/d$, and every $\epsilon$ with $2\delta<\epsilon\le4\delta(1-\delta)$, the source $(X,Y,Z=\mathrm{BEC}_\epsilon(L))$ of (G.1)-(G.3) satisfies $S(X;Y\|Z)=0<I(X;Y{\downarrow}Z)\le I_{\rm form}(X;Y\mid Z)$. The main-text source is the member $t=\frac13$, $\delta=\frac15$, $\epsilon=\frac12$.
--
--   Differences from the source:
--   - reading: 'every parameter pair in Eq. (G.2) has bipartite bound information' → the three-part conclusion S = 0 < I↓ ≤ I_form of Eq. (4) for every pair; reason: the brief's declared reading; (G.5)-(G.8) are proof steps
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - reading: I_form(X;Y|Z), described in words on p. 1 (minimal rate of pre-shared secret bits to generate (X, Y) by public discussion with a transcript simulable from Z), precise definition in Renner–Wolf [19] → formationCost: ⨅ in EReal of the rates R ≥ 0 such that for every ε > 0 and all N ≥ N₀ a protocol with ⌊RN⌋ shared uniform secret bits, private randomness and interactive public communication C outputs X'ᴺ, Y'ᴺ with (X'ᴺ, Y'ᴺ, C) within statistical distance ε of (Xᴺ, Yᴺ, W(Zᴺ)) for some channel W; reason: the paper gives only the verbal description and cites [19]; the brief declares this reading
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Appendix G (two-parameter family has bipartite bound information), p. 13

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Appendix G (two-parameter family), arXiv:2607.25838v2, p. 13: for `0 < t < 1/2`,
`d = t² + (1 − t)²`, `δ = t²/d` and every `2δ < ϵ ≤ 4δ(1 − δ)`, the source
`(X, Y, Z = BEC_ϵ(L))` of (G.1)-(G.3) has bipartite bound information,
`S(X;Y‖Z) = 0 < I(X;Y↓Z) ≤ I_form(X;Y|Z)`; the main-text source is `t = 1/3`, `δ = 1/5`,
`ϵ = 1/2`. -/
theorem appendix_G :
    (∀ t ε : ℝ, 0 < t → t < 1 / 2 → 2 * gDelta t < ε → ε ≤ 4 * gDelta t * (1 - gDelta t) →
      secretKeyRate (gSource t ε) = 0 ∧ 0 < intrinsicInfo (gSource t ε) ∧
        intrinsicInfo (gSource t ε) ≤ formationCost (gSource t ε)) ∧
    gDelta (1 / 3) = 1 / 5 ∧ gSource (1 / 3) (1 / 2) = tableI := by sorry

end BoundInfo
