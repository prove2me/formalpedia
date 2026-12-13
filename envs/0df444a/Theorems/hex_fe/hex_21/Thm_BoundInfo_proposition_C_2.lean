-- Prove2me | Theorems.hex_fe.hex_21.Thm_BoundInfo_proposition_C_2
-- name    : BoundInfo.proposition_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:11.203856+00:00
-- url     : https://prove2.me/theorems/fe21621d-94c1-5571-a11f-852ecd532186
-- title:
--   Proposition C.2 (GGK comparison): $P_{Z|XY}\succeq_{\rm ln}P_{J|XY}\Rightarrow S(X;Y\|Z)\le S(X;Y\|J)$
-- statement:
--   For a fixed honest-party law $P_{XY}$ on finite alphabets and channels $P_{Z|XY}$, $P_{J|XY}$ to finite alphabets: if $P_{Z|XY}\succeq_{\rm ln}P_{J|XY}$, then the secret-key rates of the sources $P_{XY}P_{Z|XY}$ and $P_{XY}P_{J|XY}$ satisfy $S(X;Y\|Z)\le S(X;Y\|J)$.
--
--   Differences from the source:
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: less-noisy order: every finite U (Definition B.1) → LessNoisy quantifies over U = Fin k for every k ∈ ℕ; reason: every finite alphabet is some Fin k up to relabelling
--   - encoding: random variables and channels of the paper → laws and stochastic matrices as real functions on finite types with IsLaw / IsChannel hypotheses; reason: Lean representation; same objects
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Proposition C.2, p. 9

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Proposition C.2 (GGK comparison of secret-key rates), arXiv:2607.25838v2, p. 9: for a fixed
honest-party marginal `P_{XY}`, `P_{Z|XY} ⪰ln P_{J|XY} ⟹ S(X;Y‖Z) ≤ S(X;Y‖J)`. -/
theorem proposition_C_2 {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    (pXY : X × Y → ℝ) (hp : IsLaw pXY) (WZ : X × Y → Z → ℝ) (WJ : X × Y → J → ℝ)
    (hZ : IsChannel WZ) (hJ : IsChannel WJ) (h : LessNoisy WZ WJ) :
    secretKeyRate (withEve pXY WZ) ≤ secretKeyRate (withEve pXY WJ) := by sorry

end BoundInfo
