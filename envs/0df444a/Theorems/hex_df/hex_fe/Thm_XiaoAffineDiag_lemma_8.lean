-- Prove2me | Theorems.hex_df.hex_fe.Thm_XiaoAffineDiag_lemma_8
-- name    : XiaoAffineDiag.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:06.484124+00:00
-- url     : https://prove2.me/theorems/dffef476-6336-54a5-b3d7-79633b70df7a
-- title:
--   Lemma 8 — the gate-teleportation rewrite $F_R=\sum_l\Pi_l\otimes D\bar X^lD^\dagger$ lies in $\mathcal{AD}^{(3)}$
-- statement:
--   Registers $\mathbb A$ ($n_A$ qubits) and $\mathbb B$ ($n_B$ qubits) are given, together with:
--   - $Z$-type Pauli strings $\bar Z_1,\dots,\bar Z_k$ on $\mathbb A$ (support vectors $L_j$; this is the $Q=Z$ readout);
--   - $X$-type Pauli strings $\bar X_1,\dots,\bar X_k$ on $\mathbb B$ (support vectors $\bar x_j$);
--   - a unitary $D$ on $\mathbb B$ such that every feedforward $R_l=D\bar X^lD^\dagger$, with $\bar X^l=\prod_j\bar X_j^{l_j}=X(\sum_jl_j\bar x_j)$, lies in $\mathcal{XD}^{(2)}_{n_B}$ (the lemma's premise; it holds for every $D\in\mathcal D^{(3)}_{n_B}$, the gate teleportation of Fig. S3).
--
--   Then $F_R=\sum_{l\in\mathbb F_2^k}\Pi_l\otimes R_l$, with $\Pi_l=\prod_j(I+(-1)^{l_j}\bar Z_j)/2$, lies in $\mathcal{AD}^{(3)}_{n_A+n_B}$.
--
--   Differences from the source:
--   - generalization: CSS code gate teleportation → arbitrary $Z$-type strings $\bar Z_j$ on $\mathbb A$ and $X$-type strings $\bar X_j$ on $\mathbb B$; reason: the CSS structure is not used; the logical representatives of a CSS code are such strings
--   - generalization: the diagonal gate $D$ of the gate-teleportation gadget (Fig. S3(b)) with $R_l=DX^lD^\dagger\in\mathcal{XD}^{(2)}$ → any unitary $D$ on $\mathbb B$ with $R_l\in\mathcal{XD}^{(2)}_{n_B}$ for every $l$; reason: the proof uses only $R_l\in\mathcal{XD}^{(2)}$ and $R_l=\prod_jR_{e_j}^{l_j}$, which hold for any unitary $D$; a diagonal $D$ is the special case
--   - encoding: $F_R\in\mathcal{AD}^{(3)}$ → $F_R$ equals an element of $\mathcal{AD}^{(3)}_{n_A+n_B}$ on the joint register ($\mathbb A$ first); reason: same statement
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Lemma 8, SM p. 14 (PDF p. 21); setting Section S5.1, SM p. 13

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_38.hex_80.Def_XiaoAffineDiag_feedforwardOp

open Matrix

namespace XiaoAffineDiag

/-- **Lemma 8** (arXiv:2610.03605v1, SM p. 14, PDF p. 21). Registers `A` (`n_A` qubits) and `B`
(`n_B` qubits). Let `Z̄_1, …, Z̄_k` be Z-type Pauli strings on `A` (support vectors `L_j`; the
`Q = Z` readout), `X̄_1, …, X̄_k` X-type Pauli strings on `B` (support vectors `x̄_j`), and `D` a
unitary on `B` such that every feedforward `R_l = D X̄^l D†`, `X̄^l = ∏_j X̄_j^{l_j} = X(Σ_j l_j x̄_j)`,
lies in `XD(2)_{n_B}` (the lemma's premise "`R_l = D X^l D† ∈ XD(2)`"; it holds for every
`D ∈ D(3)_{n_B}`, the gate-teleportation case of Fig. S3). Then
`F_R = Σ_{l ∈ 𝔽₂^k} Π_l ⊗ R_l` with `Π_l = ∏_j (I + (−1)^{l_j} Z̄_j)/2` lies in
`AD(3)_{n_A + n_B}`. -/
theorem lemma_8 (nA nB k : ℕ) (L : Fin k → Bits nA) (xbar : Fin k → Bits nB) (D : UG nB)
    (hR : ∀ l : Fin k → ZMod 2, ∃ E ∈ xdLevel nB 2,
      (E : Op nB) = (D : Op nB) * xMat (∑ j, l j • xbar j) * (D : Op nB)ᴴ) :
    ∃ U ∈ adGroup (nA + nB) 3, (U : Op (nA + nB)) =
      feedforwardOp ReadoutBasis.Z L
        (fun l => (D : Op nB) * xMat (∑ j, l j • xbar j) * (D : Op nB)ᴴ) := by sorry

end XiaoAffineDiag
