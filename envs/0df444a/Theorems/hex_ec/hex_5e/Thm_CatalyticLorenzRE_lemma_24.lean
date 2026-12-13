-- Prove2me | Theorems.hex_ec.hex_5e.Thm_CatalyticLorenzRE_lemma_24
-- name    : CatalyticLorenzRE.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:22.741693+00:00
-- url     : https://prove2.me/theorems/ec5e0a0e-060f-5400-b4ac-6814e65b8da1
-- title:
--   Lemma 24 — ‖h_X − h_X̃‖∞ = sup_r |L_X(r) − L_X̃(r)|
-- statement:
--   **Lemma 24.** For finite classical pairs $X,\tilde X$ (possibly of different alphabet sizes), $\sup_{\gamma\ge0}|h_X(\gamma)-h_{\tilde X}(\gamma)|=\sup_{0\le r\le1}|L_X(r)-L_{\tilde X}(r)|$, where $L_X(r)=\sup\{\sum_x\Lambda_xp_x:\Lambda\in[0,1]^n,\sum_x\Lambda_xq_x=r\}$ is the classical Lorenz curve (F.2).
--
--   Differences from the source:
--   - encoding: ‖f‖∞ = sup_{γ⩾0} |f(γ)| (9) → `supNorm f = ⨆ γ : Ici 0, |f γ|` (real supremum); reason: every function it is applied to here is bounded (curves take values in [0,1]), so the real supremum is the paper's
--   - encoding: sup over r ∈ [0,1] of |L_X − L_X̃|; L_X as a supremum (F.2) → real `⨆` over `Icc 0 1`; `lorenzCl` as a real `sSup`; reason: for r ∈ [0,1] the feasible set is nonempty (Λ ≡ r) and bounded by 1, so the real suprema are the paper's
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 24, p. 37

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 24** (Uniform distance in two curve parametrizations; arXiv:2607.01712v4, Lemma 24 and
(I.1), p. 37). For finite classical pairs `X, X̃`,
`‖h_X - h_X̃‖∞ = sup_{0 ⩽ r ⩽ 1} |L_X(r) - L_X̃(r)|`, with `L` the Lorenz curve (F.2). -/
theorem lemma_24 (X Y : CPair) (hX : X.IsFin) (hY : Y.IsFin) :
    supNorm (fun γ => X.curve γ - Y.curve γ) =
      ⨆ r : Set.Icc (0 : ℝ) 1, |lorenzCl X r - lorenzCl Y r| := by sorry

end CatalyticLorenzRE
