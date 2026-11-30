-- Prove2me | Theorems.hex_fc.hex_95.Thm_QuantumOnePCA369_PauliPCA_topk_full_dim_lossless
-- name    : QuantumOnePCA369.PauliPCA.topk_full_dim_lossless
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:01.833354+00:00
-- url     : https://prove2.me/theorems/fc95bedd-516d-5fc8-8cbd-430489b5d0d1
-- title:
--   Top-$k$ pruning is lossless when $k$ equals the block dimension (eq. (6), Lemma 4.3)
-- statement:
--   Let $A$ be a $d\times d$ matrix and let $P$ be an orthogonal projection onto a top-$k$ eigenspace of $A$ in the sense of the platform definition: $P^2=P=P^\dagger$, $\operatorname{rank}P=k$, $P$ commutes with $A$, and the Rayleigh quotients on $\operatorname{ran}P$ dominate those on $\ker P$. If $k=d$, then
--   $$P=I\qquad\text{and}\qquad \|(I-P)x\|_2^2=0\ \text{ for every }x .$$
--
--   This is the mechanism behind equation (6) in the proof of Lemma 4.3. Once the number $k$ of kept directions reaches the dimension of a block, the top-$k$ step keeps the whole space, so the pruning residual $r_s=\|(I-\Pi_s)\psi_s\|^2$ vanishes at that layer.
--
--   **Formalization Note** The top-$k$ projection is the platform predicate `IsTopKProj A Pj k`, with $k$ instantiated to the dimension `Fintype.card ι`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): "For all $\ell$ such that $2^{n-\ell}\le k$, it holds that $\tilde\Pi_s=\Pi_s$. Also note that $r_x=0$ for all $x\in\{0,1\}^n$. Thus, if $\ell_0=\lceil n-\log_2(k)\rceil\ge1$, expanding (5) gives $\sum_{s\in\{0,1\}^{\ell_0}}r_s=0$. (6)"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem topk_full_dim_lossless :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A Pj : Matrix ι ι ℂ),
      IsTopKProj A Pj (Fintype.card ι) → Pj = 1 ∧ ∀ x : ι → ℂ, normSq2 ((1 - Pj).mulVec x) = 0 := by sorry

end QuantumOnePCA369.PauliPCA
