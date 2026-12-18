-- Prove2me | Theorems.hex_fa.hex_0f.Thm_GaussConstCopies_lemma_3_2
-- name    : GaussConstCopies.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:32.095457+00:00
-- url     : https://prove2.me/theorems/fa0fbe5d-ee1b-567a-a88e-6f0dde14d9e6
-- title:
--   Lemma 3.2 — first and second moments of $S$ on $\psi^{\otimes3}$: $\langle S\rangle=p$, $\langle S^2\rangle=(p+2q)/3$
-- statement:
--   Let $H$ be any Hilbert space, $P$ an orthogonal projection on $H\otimes H$ commuting with the swap, and $S=\tfrac13(P_{12}+P_{13}+P_{23})$ on $H^{\otimes3}$. Let $p(\psi)=\langle\psi^{\otimes2},P\psi^{\otimes2}\rangle$ and $q(\psi)=\langle\psi|K_\psi^2|\psi\rangle$ with $K_\psi=(I\otimes\langle\psi|)P(I\otimes|\psi\rangle)$. Then for every pure state $\psi$:
--   $$\langle\psi^{\otimes3},S\,\psi^{\otimes3}\rangle=p(\psi),\qquad\langle\psi^{\otimes3},S^2\psi^{\otimes3}\rangle=\tfrac13\big(p(\psi)+2q(\psi)\big).$$
--
--   Differences from the source:
--   - encoding: H an arbitrary (possibly infinite-dimensional) Hilbert space → ℓ²(ι) for an arbitrary index type ι, with H⊗H = ℓ²(ι×ι) and H^{⊗3} = ℓ²(ι×ι×ι); reason: every Hilbert space is unitarily equivalent to ℓ² of an orthonormal basis, and ℓ²(α)⊗ℓ²(β) = ℓ²(α×β)
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
--   - encoding: P commutes with the swap operator → P (swapVec Φ) = swapVec (P Φ) for every Φ; reason: the same identity, with the swap written as the relabelling (i, j) ↦ (j, i)
--   - encoding: P_ab acts as P on copies a, b and as the identity on the third → ThreeCopyLift P: operators with P_ab(u_ab ⊗ v_c) = (P u)_ab ⊗ v_c for all u ∈ H⊗H, v ∈ H; reason: elementary tensors are total, so these identities determine each bounded P_ab, and P ⊗ I (relabelled) satisfies them
--   - generalization: standing assumption G ≠ ∅ of Section 3 (p. 5) → no assumption on G; reason: the statement does not involve G and its proof does not use it; with G ≠ ∅ added it is the source statement
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Lemma 3.2, p. 6

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Lemma 3.2** (arXiv:2610.06794v2, Lemma 3.2, p. 6). Let `P` be an orthogonal projection on
`H ⊗ H` commuting with the swap, `S = (P₁₂ + P₁₃ + P₂₃)/3` on `H^{⊗3}`, and `p`, `q` as in
Eqs. (3.1), (3.5). For every pure state `ψ`: `⟨S⟩_{ψ^{⊗3}} = p(ψ)` and
`⟨S²⟩_{ψ^{⊗3}} = (p(ψ) + 2 q(ψ))/3`. -/
theorem lemma_3_2 {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (L : ThreeCopyLift P) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    inner ℂ (tpow3 ψ) (Sop L (tpow3 ψ)) = ((pAcc P ψ : ℝ) : ℂ) ∧
      inner ℂ (tpow3 ψ) ((Sop L ∘L Sop L) (tpow3 ψ)) =
        (((pAcc P ψ + 2 * qVal P ψ) / 3 : ℝ) : ℂ) := by sorry

end GaussConstCopies
