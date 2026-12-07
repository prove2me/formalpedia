-- Prove2me | Theorems.hex_e7.hex_1b.Thm_HaagDuality2D_theorem_4_1_3
-- name    : HaagDuality2D.theorem_4_1_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:31.254644+00:00
-- url     : https://prove2.me/theorems/e71b6325-16f7-57bb-92fc-4789773d312f
-- title:
--   Theorem 4.1.3 — observables inside a cone-like region are reproduced outside on the ground space (corrected: Eq. (105))
-- statement:
--   Let $A$ be a biconnected C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$ and $\Gamma$ a cone-like region (Definition 4.1.1). For $\ell\in\mathbb N$ set $L:=[-6\ell,6\ell]^2\cap\mathbb Z^2$, $\Lambda:=L\cap\Gamma$, $\Sigma:=[-\ell,\ell]^2\cap\Gamma$. Then for all sufficiently large $\ell$ there are subregions $\tilde\Sigma\subset L\setminus\Lambda$, $R\subseteq\Lambda\setminus\Sigma$, $\tilde R\subseteq(L\setminus\Lambda)\setminus\tilde\Sigma$ such that
--   1. $\Sigma,\tilde\Sigma,\Lambda,L\setminus\Lambda,R,\tilde R$ are comb-like;
--   2. $\Sigma\cup R$ and $\tilde\Sigma\cup\tilde R$ are comb-like unions of plaquettes;
--   3. $\partial\Lambda\cap\partial\Sigma\supseteq\partial\Lambda\cap\partial\tilde\Sigma$;
--   4. $|\partial\tilde\Sigma\setminus\partial\Lambda|\ge|\partial\Sigma\setminus\partial\Lambda|$;
--
--   and a $\mathbb C$-linear, $*$-preserving map $X_\Sigma\mapsto Y_{\tilde\Sigma}$ from $\operatorname{End}H_\Sigma$ to $\operatorname{End}H_{\tilde\Sigma}$ with
--   $$Q_\Lambda\circ X_\Sigma\circ\Gamma_L=Q_{L\setminus\Lambda}\circ Y_{\tilde\Sigma}\circ\Gamma_L\qquad\text{for all }X_\Sigma\in\operatorname{End}H_\Sigma,$$
--   operators on subregions acting on $H_L$ tensored with the identity.
--
--   This is the tensor-network input that verifies items 3–5 of Assumption 2.2.1 for cone-like regions.
--
--   Differences from the source:
--   - encoding: '$\Gamma\subset\mathbb Z^2$ a cone-like region' → the lattice points of a cone-like region $\Gamma\subset\mathbb R^2$; reason: Section 1's convention $\mathcal A_\Gamma=\mathcal A_{\Gamma\cap\mathbb Z^2}$
--   - reading: biconnectedness of $A$ assumed throughout Sections 3.7 and 4 (pp. 35, 39) → hypothesis `P.IsBiconnected`; reason: standing assumption of the section in which the result is stated
--   - correction: Eq. (105): $C_{\kappa'}\subseteq\Gamma\subseteq C_{\kappa'}$ → $C_\kappa\subseteq\Gamma\subseteq C_{\kappa'}$ for some cones $C_\kappa,C_{\kappa'}$; reason: as printed $\Gamma$ would equal a cone, which is never the region between two staircase paths, so no cone-like region would exist; the figure on p. 39 (inner angle $\kappa$, outer angle $\kappa'$) and Lemma A.0.2 use an inner and an outer cone
--   - reading: Definition 4.1.1: $L_1\cap L_2=\emptyset$ → $L_1\cap L_2=\{a\}$; reason: both paths start at $a$, so the intersection always contains $a$
--   - encoding: the open region between $L_1$ and $L_2$, taken counterclockwise from $L_1$ to $L_2$ → the connected component of $\mathbb R^2\setminus(L_1\cup L_2)$ containing the point at distance $\sqrt2/4$ from $a$, $45^\circ$ counterclockwise from the first step of $L_1$; reason: near $a$ only the first segments of the paths are present, so this point lies in the sector swept counterclockwise from $L_1$ to $L_2$
--   - encoding: $Q_\Lambda=\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ with any valid $\tilde\kappa_{\partial\Lambda}$ (Eq. (86)) → $Q_\Lambda$ built with a fixed valid choice `kappaChoice Λ`; reason: the paper allows any valid choice; existence of one is Remark 3.4.7
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 40, Theorem 4.1.3

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

attribute [local instance] Classical.propDecidable

namespace HaagDuality2D

/-- Theorem 4.1.3: let `Γ` be a cone-like region, `L = [-6ℓ, 6ℓ]² ∩ ℤ²`, `Λ = L ∩ Γ`,
`Σ = [-ℓ, ℓ]² ∩ Γ`. For all sufficiently large `ℓ` there are `Σ̃ ⊂ L \ Λ`, `R ⊆ Λ \ Σ`,
`R̃ ⊆ (L \ Λ) \ Σ̃` with (i) `Σ, Σ̃, Λ, L \ Λ, R, R̃` comb-like, (ii) `Σ ∪ R`, `Σ̃ ∪ R̃` comb-like
unions of plaquettes, (iii) `∂Λ ∩ ∂Σ ⊇ ∂Λ ∩ ∂Σ̃`, (iv) `|∂Σ̃ \ ∂Λ| ≥ |∂Σ \ ∂Λ|`, and a
`ℂ`-linear ∗-preserving map `X_Σ ↦ Y_{Σ̃}` from `End H_Σ` to `End H_{Σ̃}` with
`Q_Λ X_Σ Γ_L = Q_{L \ Λ} Y_{Σ̃} Γ_L` (operators on `H_L`). -/
theorem theorem_4_1_3 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (hbic : P.IsBiconnected)
    (Γ : Set (ℝ × ℝ)) (hΓ : IsConeLikeRegion Γ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      let L : Finset Site := box (6 * ℓ)
      let Λ : Finset Site := L.filter (· ∈ latticePts Γ)
      let S : Finset Site := (box ℓ).filter (· ∈ latticePts Γ)
      ∃ St R Rt : Finset Site,
        St ⊆ L \ Λ ∧ R ⊆ Λ \ S ∧ Rt ⊆ (L \ Λ) \ St ∧
        -- (i)
        IsCombLike (S : Set Site) ∧ IsCombLike (St : Set Site) ∧ IsCombLike (Λ : Set Site) ∧
        IsCombLike ((L \ Λ : Finset Site) : Set Site) ∧ IsCombLike (R : Set Site) ∧
        IsCombLike (Rt : Set Site) ∧
        -- (ii)
        IsCombLike ((S ∪ R : Finset Site) : Set Site) ∧ IsUnionOfPlaquettes (S ∪ R) ∧
        IsCombLike ((St ∪ Rt : Finset Site) : Set Site) ∧ IsUnionOfPlaquettes (St ∪ Rt) ∧
        -- (iii)
        bdry Λ ∩ bdry St ⊆ bdry Λ ∩ bdry S ∧
        -- (iv)
        (bdry S \ bdry Λ).card ≤ (bdry St \ bdry Λ).card ∧
        ∃ Y : LocalAlg (Dir → Fin n) S →ₗ[ℂ] LocalAlg (Dir → Fin n) St,
          (∀ X, Y Xᴴ = (Y X)ᴴ) ∧
          ∀ X, ext L (P.QTN Φ Λ) * ext L X * P.GammaReg Φ L =
            ext L (P.QTN Φ (L \ Λ)) * ext L (Y X) * P.GammaReg Φ L := by sorry

end HaagDuality2D
