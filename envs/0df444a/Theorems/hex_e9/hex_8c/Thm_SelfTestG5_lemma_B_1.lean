-- Prove2me | Theorems.hex_e9.hex_8c.Thm_SelfTestG5_lemma_B_1
-- name    : SelfTestG5.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:44.729008+00:00
-- url     : https://prove2.me/theorems/e98c8a27-0002-5e31-a518-ed81315db4f4
-- title:
--   Lemma B.1 — Alice's coherent label nearly agrees with Bob's: $\sum_i\|(K_i-Q_i)\Omega\|^2+\sum_j\|L_j\Omega\|^2\le4\delta^2$
-- statement:
--   For every projective strategy (projective measurements $A_{xa}$, $B_{yb}$, normalized $\Omega\in H_A\otimes H_B\otimes H_E$) and $\delta\ge0$ with the loss bound $\sum_{w(x,y,a,b)=0}\|A_{xa}B_{yb}\Omega\|^2\le\delta^2$ (B.1),
--
--   $$\sum_{i=0}^4\|(K_i-Q_i)\Omega\|^2+\sum_{j=0}^1\|L_j\Omega\|^2\le4\delta^2\quad\text{(B.11)},$$
--
--   with $K_i$, $L_j$ Alice's branches (B.4) and $Q_i=B_{0i}$.
--
--   Differences from the source:
--   - encoding: a projective strategy with a fixed normalized purification $\Omega$ → projective measurement families (Hermitian idempotent matrices summing to $I$) on arbitrary finite $H_A$, $H_B$ and a unit vector $\Omega\in(H_A\otimes H_B)\otimes H_E$; reason: every unit vector purifies its own reduced state, so this is the same family of instances
--   - generalization: $\delta=\sqrt{12\varepsilon}$ for the strategy's $\varepsilon\in[0,1]$ with the loss bound (B.1) → any real $\delta\ge0$ with $\sum_{w=0}\|A_{xa}B_{yb}\Omega\|^2\le\delta^2$; reason: taking $\delta=\sqrt{12\varepsilon}$ gives the paper's statement; the proof uses only (B.1), as the Appendix B preamble says
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma B.1, p. 16

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma B.1** (arXiv:2609.24349v1, p. 16). For every projective strategy (projective
measurements `A_xa` on `H_A`, `B_yb` on `H_B`, any finite dimensions, a normalized purification
`Ω ∈ H_A ⊗ H_B ⊗ H_E`) and every `δ ≥ 0` with the loss bound
`Σ_{w(x,y,a,b)=0} ‖A_xa B_yb Ω‖² ≤ δ²` (B.1),
`Σ_{i=0}^4 ‖(K_i − Q_i)Ω‖² + Σ_{j=0}^1 ‖L_j Ω‖² ≤ 4δ²` (B.11), with `K_i`, `L_j` Alice's branches
(B.4) and `Q_i = B_{0i}`. -/
theorem lemma_B_1 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hloss : lossSum A B Ω ≤ δ ^ 2) :
    ∑ i : Fin 5, vnorm ((aliceOp (labelK A i) - bobOp (labelQ B i)) *ᵥ Ω) ^ 2 +
      ∑ j : Fin 2, vnorm (aliceOp (labelL A j) *ᵥ Ω) ^ 2 ≤ 4 * δ ^ 2 := by sorry

end SelfTestG5
