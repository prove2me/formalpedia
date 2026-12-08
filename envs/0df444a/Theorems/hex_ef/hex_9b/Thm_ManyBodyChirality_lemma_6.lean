-- Prove2me | Theorems.hex_ef.hex_9b.Thm_ManyBodyChirality_lemma_6
-- name    : ManyBodyChirality.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:47.128045+00:00
-- url     : https://prove2.me/theorems/ef9bcd12-329e-530d-80d3-31dd283de2f4
-- title:
--   Lemma 6 — decoupling of a four-party pure state with $I(L:K_RR)=I(R:K_LL)=0$
-- statement:
--   Let $|\Psi\rangle$ be a pure state (unit vector) on $\mathcal H_L\otimes\mathcal H_{K_L}\otimes\mathcal H_{K_R}\otimes\mathcal H_R$ (finite-dimensional) such that
--   $$I(L:K_RR)=I(R:K_LL)=0 .$$
--   Then there are finite-dimensional $\hat L,\hat K_L,\hat K_R,\hat R$, isometries $V_{K_L}:\hat L\otimes\hat K_L\to K_L$ and $V_{K_R}:\hat R\otimes\hat K_R\to K_R$, and unit vectors $|\psi\rangle_{L\hat L}$, $|\psi\rangle_{\hat K_L\hat K_R}$, $|\psi\rangle_{R\hat R}$ with
--   $$|\Psi\rangle=(I_L\otimes V_{K_L}\otimes V_{K_R}\otimes I_R)\,|\psi\rangle_{L\hat L}\otimes|\psi\rangle_{\hat K_L\hat K_R}\otimes|\psi\rangle_{R\hat R}$$
--   (tensor factors reordered).
--
--   This is the decoupling step that makes the concentrating unitary of Lemma 4 factorize as $U_L\otimes U_R$.
--
--   **Formalization Note** Mutual information is the published `WildeQIT.AFW.qMutualInfo` (base-2 entropies) of the reduced states, written as matrices on $L\times(K_R\times R)$ and $R\times(K_L\times L)$.
--
--   Differences from the source: none.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 27, Lemma 6, eqs. (82)–(83)

import Mathlib
import Definitions.hex_1a.hex_a8.Def_WildeQIT_AFW_qMutualInfo

open Matrix

namespace ManyBodyChirality

/-- **Lemma 6** (arXiv:2606.20472v1, p. 27, eqs. (82)–(83)). Let `|Ψ⟩` be a pure state (unit
vector) on `L ⊗ K_L ⊗ K_R ⊗ R` with `I(L : K_R R) = I(R : K_L L) = 0`. Then there are isometries
`V_{K_L} : L̂ ⊗ K̂_L → K_L`, `V_{K_R} : R̂ ⊗ K̂_R → K_R` and unit vectors `ψ_{LL̂}`, `ψ_{K̂_L K̂_R}`,
`ψ_{RR̂}` with `|Ψ⟩ = (I_L ⊗ V_{K_L} ⊗ V_{K_R} ⊗ I_R)(|ψ⟩_{LL̂} ⊗ |ψ⟩_{K̂_L K̂_R} ⊗ |ψ⟩_{RR̂})`. -/
theorem lemma_6 {L KL KR R : Type} [Fintype L] [DecidableEq L] [Fintype KL] [DecidableEq KL]
    [Fintype KR] [DecidableEq KR] [Fintype R] [DecidableEq R]
    (Ψ : L × KL × KR × R → ℂ) (hΨ : ∑ x, ‖Ψ x‖ ^ 2 = 1)
    (h₁ : WildeQIT.AFW.qMutualInfo (Matrix.of fun (x y : L × (KR × R)) =>
        ∑ kl : KL, Ψ (x.1, kl, x.2.1, x.2.2) * star (Ψ (y.1, kl, y.2.1, y.2.2))) = 0)
    (h₂ : WildeQIT.AFW.qMutualInfo (Matrix.of fun (x y : R × (KL × L)) =>
        ∑ kr : KR, Ψ (x.2.2, x.2.1, kr, x.1) * star (Ψ (y.2.2, y.2.1, kr, y.1))) = 0) :
    ∃ (nL nKL nKR nR : ℕ) (VL : Matrix KL (Fin nL × Fin nKL) ℂ)
      (VR : Matrix KR (Fin nR × Fin nKR) ℂ) (ψL : L × Fin nL → ℂ) (ψK : Fin nKL × Fin nKR → ℂ)
      (ψR : R × Fin nR → ℂ),
      VLᴴ * VL = 1 ∧ VRᴴ * VR = 1 ∧
      ∑ x, ‖ψL x‖ ^ 2 = 1 ∧ ∑ x, ‖ψK x‖ ^ 2 = 1 ∧ ∑ x, ‖ψR x‖ ^ 2 = 1 ∧
      ∀ l kl kr r, Ψ (l, kl, kr, r) =
        ∑ a : Fin nL, ∑ b : Fin nKL, ∑ c : Fin nKR, ∑ e : Fin nR,
          VL kl (a, b) * VR kr (e, c) * ψL (l, a) * ψK (b, c) * ψR (r, e) := by sorry

end ManyBodyChirality
