-- Prove2me | Theorems.hex_e0.hex_c2.Thm_WeightedThreeSetPacking_Main_sheetCover_squareLocal
-- name    : WeightedThreeSetPacking.Main.sheetCover_squareLocal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:16:54.643123+00:00
-- url     : https://prove2.me/theorems/e0c242e4-5d59-47e4-bbf0-2c6f12492f38
-- title:
--   Bounded square local optimality lifts to sheet coverings of $G[A\cup O]$
-- statement:
--   Let $(G,w,A,O)$ be a weighted conflict graph satisfying the standing assumptions: positive weights on $A\cup O$, $A$ and $O$ independent, degree bounds and a maximum-weight center assignment. Suppose every vertex of $G$ lies in $A\cup O$, so that $G=G[A\cup O]$. Suppose also that $A$ is square locally optimal for $s$-exchanges: every independent $X\subseteq V(G)\setminus A$ with $|X|\le 3s$ satisfies
--   $$w^2(X)\le w^2\big(N(X,A)\big).$$
--   Then every $M$-sheet covering $(\tilde G,\tilde A,\tilde O)$ of $G$, with weights and $A$, $O$ pulled back, is again square locally optimal for $s$-exchanges.
--
--   The lift therefore preserves the local optimality used by the layered analysis. The hypothesis $V(G)=A\cup O$ is necessary: lifts of vertices outside $A\cup O$ can form independent sets whose projections are not independent.
--
--   **Formalization Note** `SquareLocal E s` quantifies over all independent `X ⊆ univ \ E.A` with `X.card ≤ 3 * s`.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, §3.1, pp. 7–8 (the lift preserves bounded square local optimality); Thiery, PhD thesis (QMUL 2023), proof of Lemma 2.5.7

import Definitions.hex_23.hex_fa.Def_WeightedThreeSetPacking_Main_Cover

namespace WeightedThreeSetPacking.Main

/-- Bounded square local optimality lifts to a sheet covering of `G[A ∪ O]`
(Tong and Xu, arXiv:2610.10036v1, §3.1, pp. 7–8; Thiery [Thi23, Lemma 2.5.7]). -/
theorem sheetCover_squareLocal {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Analysis V) (E : Analysis W) (hvalid : ValidAnalysis D)
    (hAO : ∀ v, v ∈ D.A ∪ D.O)
    (p : W → V) (M : ℕ) (hcover : SheetCover D E p M) (s : ℕ) (hlocal : SquareLocal D s) :
    SquareLocal E s := by sorry

end WeightedThreeSetPacking.Main
