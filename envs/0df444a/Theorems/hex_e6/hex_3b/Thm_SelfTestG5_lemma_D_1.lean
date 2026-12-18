-- Prove2me | Theorems.hex_e6.hex_3b.Thm_SelfTestG5_lemma_D_1
-- name    : SelfTestG5.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:38:35.851619+00:00
-- url     : https://prove2.me/theorems/e63b6caa-7cc4-5719-9539-bce75ee331e3
-- title:
--   Lemma D.1 — at perfect score the fixed circuit intertwines every effect with the ideal one on the supports and extracts $\psi_\star$
-- statement:
--   For a perfect projective strategy (projective measurements $A_{xa}$, $B_{yb}$, a normalized $\Omega\in H_A\otimes H_B\otimes H_E$ with zero loss, i.e. winning probability one), the fixed isometries $V_A$, $V_B$ of (B.10) satisfy, on the respective local reduced-state supports (support projections $s_A$, $s_B$),
--
--   $$V_AA_{xa}=(A^\star_{xa}\otimes I)V_A,\qquad V_BB_{yb}=(B^\star_{yb}\otimes I)V_B\quad\text{(D.1)},$$
--
--   and their joint action on the state extracts $|\psi_\star\rangle$: $(V_A\otimes V_B\otimes I)\Omega=|\psi_\star\rangle\otimes\chi$ for some residual vector $\chi$.
--
--   Differences from the source:
--   - encoding: a projective strategy with a fixed normalized purification $\Omega$ → projective measurement families (Hermitian idempotent matrices summing to $I$) on arbitrary finite $H_A$, $H_B$ and a unit vector $\Omega\in(H_A\otimes H_B)\otimes H_E$; reason: every unit vector purifies its own reduced state, so this is the same family of instances
--   - encoding: perfect strategy; identities on the local reduced-state supports; 'extracts $|\psi_\star\rangle$' → zero loss $\sum_{w=0}\|A_{xa}B_{yb}\Omega\|^2=0$; both sides multiplied on the right by the support projection; $\exists\chi$ with $(V_A\otimes V_B\otimes I)\Omega=\Phi$ (registers reordered as in $\Phi$); reason: for a unit $\Omega$ winning probability one is zero loss; restriction to the support is right multiplication by its projection
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma D.1, p. 28

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
import Definitions.hex_46.hex_47.Def_SelfTestG5_Support

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma D.1** (arXiv:2609.24349v1, p. 28). For a perfect projective strategy (projective
measurements `A_xa`, `B_yb`, a normalized `Ω ∈ H_A ⊗ H_B ⊗ H_E` with zero loss, i.e.
`ω = 1` for its reduced state), the fixed isometries `V_A`, `V_B` of (B.10) satisfy, on the
respective local reduced-state supports (support projections `s_A`, `s_B`),
`V_A A_xa = (A⋆_xa ⊗ I) V_A` and `V_B B_yb = (B⋆_yb ⊗ I) V_B` (D.1), and their joint action on the
state extracts `|ψ⋆⟩`: `(V_A ⊗ V_B ⊗ I)Ω = |ψ⋆⟩ ⊗ χ` for some residual `χ`. -/
theorem lemma_D_1 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (hperf : lossSum A B Ω = 0) (sA : Matrix ιA ιA ℂ) (sB : Matrix ιB ιB ℂ)
    (hsA : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)))))
    (hsB : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω))))) :
    (∀ x a, VAmat A * A x a * sA =
        (Astar x a ⊗ₖ (1 : Matrix (ιA × Fin 3) (ιA × Fin 3) ℂ)) * VAmat A * sA) ∧
    (∀ y b, VBmat B * B y b * sB = (Bstar y b ⊗ₖ (1 : Matrix ιB ιB ℂ)) * VBmat B * sB) ∧
    ∃ χ : ((ιA × Fin 3) × ιB) × ιE → ℂ,
      ((VAmat A ⊗ₖ VBmat B) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω = tensorPsi χ := by sorry

end SelfTestG5
