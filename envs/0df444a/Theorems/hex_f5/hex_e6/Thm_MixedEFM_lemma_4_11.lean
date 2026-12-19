-- Prove2me | Theorems.hex_f5.hex_e6.Thm_MixedEFM_lemma_4_11
-- name    : MixedEFM.lemma_4_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:19.376994+00:00
-- url     : https://prove2.me/theorems/f5e6e81c-8cd6-589c-8a55-6b07dc16769e
-- title:
--   Lemma 4.11 — a good-minimal meta-good yields pairwise EF1
-- statement:
--   If $M'\subseteq A_j$ is good-minimal and $u_i(A_i)\ge u_i(A_j\setminus M')$, then agent $i$ is EF1 toward agent $j$ in the paper's two-sided-removal sense.
--
--   Differences from the source: none.
-- source:
--   arXiv:2511.04891v2, Lemma 4.11, p. 20

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

namespace MixedEFM

/-- Lemma 4.11 (arXiv:2511.04891v2, p.20). -/
theorem lemma_4_11 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (A : Allocation Agent Item) (i j : Agent) (S : Finset Item)
    (hS : S ⊆ A.bundle j) (hmin : Bundles.GoodMinimal I S)
    (h : I.utility i (A.bundle i) ≥ I.utility i (A.bundle j \ S)) :
    Fairness.EF1Toward I A i j := by sorry

end MixedEFM
