-- Prove2me | Theorems.hex_de.hex_4f.Thm_BoundInfo_eq_D_10
-- name    : BoundInfo.eq_D_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:37.115562+00:00
-- url     : https://prove2.me/theorems/de4f29d4-7234-5774-8ade-c5516a130721
-- title:
--   Eq. (D.10): Eve's channel is less noisy than $J$'s, via $I(U;Z)=\frac12I(U;L)$, $I(U;J)\le\frac9{25}I(U;L)$
-- statement:
--   For every finite $U$ and every law $P_{U,XY}$, generate $L$ from $(X,Y)$ by (D.5), then $Z=\mathrm{BEC}_{1/2}(L)$ and $J=\mathrm{BSC}_{1/5}(L)$: $I(U;Z)=\frac12I(U;L)$ and $I(U;J)\le\frac9{25}I(U;L)$ (D.9). Hence $P_{Z|XY}\succeq_{\rm ln}P_{J|XY}$ (D.10). The channel $P_{Z|XY}$ is the one that produces the Table I source from $P_{XY}$ (p. 10).
--
--   Differences from the source:
--   - reading: P_{Z|XY} of (D.10) is Eve's channel of the Table I source (p. 10: sending L through BEC(1/2) 'reproduces Table I') → the conjunct tableI = withEve tableIMarginal eveChannelZ; reason: it fixes which channel (D.10) is about
--   - encoding: less-noisy order: every finite U (Definition B.1) → LessNoisy quantifies over U = Fin k for every k ∈ ℕ; reason: every finite alphabet is some Fin k up to relabelling
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (D.10) (Eve's channel is less noisy than J's), p. 11

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (D.10) with (D.9), arXiv:2607.25838v2, p. 11: for any auxiliary `U` and any input law
`P_{U,XY}`, generating `L` by (D.5) and then `Z = BEC_{1/2}(L)`, `J = BSC_{1/5}(L)`,
`I(U;Z) = ½ I(U;L)` and `I(U;J) ≤ (9/25) I(U;L)`; hence `P_{Z|XY} ⪰ln P_{J|XY}`. The channel
`P_{Z|XY}` is the one that generates Table I (p. 10, after (D.4)). -/
theorem eq_D_10 :
    (∀ (U : Type) [Fintype U] (p : U × (Fin 2 × Fin 2) → ℝ), IsLaw p →
      mutualInfo (pushChannel p eveChannelZ) =
          (1 / 2) * mutualInfo (pushChannel p latentChannel) ∧
        mutualInfo (pushChannel p eveChannelJ) ≤
          (9 / 25) * mutualInfo (pushChannel p latentChannel)) ∧
    LessNoisy eveChannelZ eveChannelJ ∧
    tableI = withEve tableIMarginal eveChannelZ := by sorry

end BoundInfo
