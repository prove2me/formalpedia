-- Prove2me | Theorems.hex_ea.hex_c7.Thm_AuctionDualityCert_lemma_1
-- name    : AuctionDualityCert.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:03.018207+00:00
-- url     : https://prove2.me/theorems/eac714dc-1fcc-5239-8a8d-c0c23b97015e
-- title:
--   Lemma 1 — the partial Lagrangian is bounded above over $P(D^{\mathcal G})$ iff $\lambda$ conserves flow
-- statement:
--   **Lemma 1 [Flow Conservation].** For a dual solution $\lambda\ge0$ of the discrete revenue LP (2), $\max_{(x,p)\in P(D^{\mathcal G})}\mathcal L^{\mathcal G}(\lambda,x,p)<\infty$ if and only if $\lambda$ satisfies flow conservation (3): for every bidder $i$, profile $v_{-i}$ and type $v_i$, $\sum_{v_i'\in\mathrm{supp}(D_i^{\mathcal G})\cup\{\varnothing\}}\lambda_i^{v_{-i}}(v_i,v_i')=f^{\mathcal G}(v)+\sum_{v_i'\in\mathrm{supp}(D_i^{\mathcal G})}\lambda_i^{v_{-i}}(v_i',v_i)$.
--
--   Differences from the source:
--   - generalization: the discrete distribution $D^{\mathcal G}$ on $\mathrm{supp}(D^{\mathcal G})$ of a grid → every finite-support setting (positive PMF on finite type sets $S_i\subseteq\mathbb R^m$, independent bidders; the published `FiniteSetting`); reason: the result does not use the grid structure; the discretization $D^{\mathcal G}$ is one such setting
--   - encoding: $\max_{(x,p)\in P(D^{\mathcal G})}\mathcal L^{\mathcal G}<\infty$ → the published `dualFunction` (an `EReal` supremum over $P(D^{\mathcal G})$) $<\top$; reason: the maximum may be $+\infty$
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Lemma 1, p. 6

import Mathlib
import Definitions.hex_88.hex_a7.Def_DSICCompComp_Supplement_dualFunction
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Lemma 1 [Flow Conservation]** (arXiv:2606.10112v1, Lemma 1, p. 6): for a dual solution `λ ≥ 0`
of the discrete LP (2), `max_{(x,p) ∈ P(D^G)} L^G(λ, x, p) < ∞` iff `λ` satisfies flow conservation (3).

**Formalization Note** Stated for every finite-support setting `E` (a positive PMF on finite type sets
`S_i ⊆ ℝ^m`, bidders independent); the discretization `D^G` on `supp(D^G)` is one such setting. The
maximum is the published `dualFunction` (an `EReal` supremum of the partial Lagrangian over `P(D^G)`). -/
theorem lemma_1 {n m : ℕ} (E : FiniteSetting n m) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) :
    dualFunction E lam < ⊤ ↔ FlowConservation E lam := by sorry

end AuctionDualityCert
