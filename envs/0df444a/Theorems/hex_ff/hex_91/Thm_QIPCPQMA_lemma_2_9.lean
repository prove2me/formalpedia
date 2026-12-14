-- Prove2me | Theorems.hex_ff.hex_91.Thm_QIPCPQMA_lemma_2_9
-- name    : QIPCPQMA.lemma_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:35.474918+00:00
-- url     : https://prove2.me/theorems/ff91cf75-5b50-5e00-8506-469d96a811b6
-- title:
--   Lemma 2.9 — symplectic logical bases $F,G$ of a CSS code
-- statement:
--   Let $C=\mathrm{CSS}(H_X,H_Z)$ be a CSS code on $M$ qubits ($H_XH_Z^{\top}=0$) with $B_q=\dim\ker H_X-\dim\mathrm{Im}\,H_Z^{\top}$ logical qubits. Then there exist $F,G\in\mathbb F_2^{B_q\times M}$ such that
--
--   1. $X(F_1),\dots,X(F_{B_q})$ are $B_q$ linearly independent logical operators made of $X$ and $I$, and $Z(G_1),\dots,Z(G_{B_q})$ are $B_q$ linearly independent logical operators made of $Z$ and $I$;
--   2. for all $i,j$,
--   $$X(F_i)Z(G_j)=(-1)^{1(i=j)}Z(G_j)X(F_i);$$
--   3. $FH_Z^{\top}=GH_X^{\top}=0$ (eq. (1)).
--
--   These bases define the encoding map $E_q$ and the logical read-out matrices $K_X=F$, $K_Z=G$ used throughout the protocol.
--
--   Differences from the source:
--   - reading: B_q linearly independent logical operators → the rows of F (resp. G) are linearly independent over F_2 and each X(F_i), Z(G_j) commutes with every stabilizer generator; reason: the standard meaning; independence modulo the stabilizer group follows from the commutation relation in clause 2
--   - encoding: an [M, B_q, d_q] CSS code → H_X H_Zᵀ = 0 and B_q = dim ker H_X − dim Im H_Zᵀ (the distance is not used); reason: Definition 2.7's parameters; d_q does not enter the statement
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 12, PDF 15, Lemma 2.9

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 2.9 (p. 12, PDF 15). For every CSS code `C = CSS(H_X, H_Z)` on
`M` qubits with `B_q` logical qubits there are `F, G ∈ 𝔽₂^{B_q×M}` such that the `X(F_i)` are
`B_q` linearly independent logical operators made of `X` and `I`, the `Z(G_j)` are `B_q`
linearly independent logical operators made of `Z` and `I`,
`X(F_i)Z(G_j) = (-1)^{1(i=j)} Z(G_j)X(F_i)`, and `F H_Zᵀ = G H_Xᵀ = 0` (eq. (1)). -/
theorem lemma_2_9 {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (hcss : IsCSS HX HZ) (hB : B = logicalDim HX HZ) :
    ∃ F G : Matrix (Fin B) (Fin M) (ZMod 2), IsLogicalBasis HX HZ F G := by sorry

end QIPCPQMA
