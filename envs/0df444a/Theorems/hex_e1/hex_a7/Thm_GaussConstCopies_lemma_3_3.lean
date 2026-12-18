-- Prove2me | Theorems.hex_e1.hex_a7.Thm_GaussConstCopies_lemma_3_3
-- name    : GaussConstCopies.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:36.854028+00:00
-- url     : https://prove2.me/theorems/e1a7f4d9-cb47-56f7-89e4-b38cbd7ad37c
-- title:
--   Lemma 3.3 — spectral gap of $S$ gives $\|\operatorname{grad}p\|^2\ge16(p-\tfrac32\alpha)(1-p)$
-- statement:
--   Let $H$ be any Hilbert space, $P$ an orthogonal projection on $H\otimes H$ commuting with the swap, and $S=\tfrac13(P_{12}+P_{13}+P_{23})$. Suppose $\mathrm{spec}(S)\subseteq[0,\alpha]\cup\{1\}$ for some $\alpha\in[0,1]$. Then for every pure state $\psi$:
--   $$\|\operatorname{grad}p(\psi)\|^2\ \ge\ 16\Big(p(\psi)-\tfrac32\alpha\Big)\big(1-p(\psi)\big).$$
--
--   Differences from the source:
--   - encoding: H an arbitrary (possibly infinite-dimensional) Hilbert space → ℓ²(ι) for an arbitrary index type ι, with H⊗H = ℓ²(ι×ι) and H^{⊗3} = ℓ²(ι×ι×ι); reason: every Hilbert space is unitarily equivalent to ℓ² of an orthonormal basis, and ℓ²(α)⊗ℓ²(β) = ℓ²(α×β)
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
--   - encoding: P commutes with the swap operator → P (swapVec Φ) = swapVec (P Φ) for every Φ; reason: the same identity, with the swap written as the relabelling (i, j) ↦ (j, i)
--   - encoding: P_ab acts as P on copies a, b and as the identity on the third → ThreeCopyLift P: operators with P_ab(u_ab ⊗ v_c) = (P u)_ab ⊗ v_c for all u ∈ H⊗H, v ∈ H; reason: elementary tensors are total, so these identities determine each bounded P_ab, and P ⊗ I (relabelled) satisfies them
--   - encoding: spec(S) ⊆ [0, α] ∪ {1} → spectrum ℂ S ⊆ ofReal''[0, α] ∪ {1} (gapSet); reason: the complex spectrum of the bounded operator; S is self-adjoint, so this is the same condition
--   - reading: ‖grad p‖² ≥ 16 (p − 3α/2)(1 − p) (as functions on P(H)) → the inequality at every unit vector ψ; reason: the proof establishes it 'for every ψ ∈ P(H)'
--   - generalization: standing assumption G ≠ ∅ of Section 3 (p. 5) → no assumption on G; reason: the statement does not involve G and its proof does not use it; with G ≠ ∅ added it is the source statement
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Lemma 3.3, p. 6

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Lemma 3.3** (arXiv:2610.06794v2, Lemma 3.3, p. 6). Let `P` be an orthogonal projection on
`H ⊗ H` commuting with the swap and `S = (P₁₂ + P₁₃ + P₂₃)/3`. If `spec(S) ⊆ [0, α] ∪ {1}` for some
`α ∈ [0, 1]`, then for every pure state `ψ`: `‖grad p(ψ)‖² ≥ 16 (p(ψ) − 3α/2)(1 − p(ψ))`. -/
theorem lemma_3_3 {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (L : ThreeCopyLift P) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hspec : spectrum ℂ (Sop L) ⊆ gapSet α) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    16 * (pAcc P ψ - 3 / 2 * α) * (1 - pAcc P ψ) ≤ ‖gradField P ψ‖ ^ 2 := by sorry

end GaussConstCopies
