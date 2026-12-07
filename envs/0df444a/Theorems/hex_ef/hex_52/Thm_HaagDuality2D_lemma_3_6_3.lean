-- Prove2me | Theorems.hex_ef.hex_52.Thm_HaagDuality2D_lemma_3_6_3
-- name    : HaagDuality2D.lemma_3_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:59.026427+00:00
-- url     : https://prove2.me/theorems/ef52cbff-9356-574c-a6ea-9ca0c6dc53a6
-- title:
--   Lemma 3.6.3 — $Q_{P\cup Q}=Q_PQ_Q$ and $Q_\Lambda=\prod_PQ_P$
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$, and $Q_\Lambda=\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ (Eq. (86)); operators on a subregion act on larger regions tensored with the identity.
--   1. For any two plaquettes $P,Q$: $Q_{P\cup Q}=Q_P\circ Q_Q$. In particular the local terms $Q_P^\perp=1-Q_P$ commute pairwise (on any region containing both plaquettes).
--   2. If $\Lambda$ is comb-like and a union of plaquettes, then $Q_\Lambda=\prod_{P\subseteq\Lambda}Q_P$, and the ground-state projections have the intersection property $\operatorname{Im}Q_\Lambda=\bigcap_{P\subseteq\Lambda}\operatorname{Im}Q_P$.
--
--   This shows that the parent Hamiltonian is commuting and that its ground space is the intersection of the local ground spaces.
--
--   Differences from the source:
--   - reading: $Q_{P\cup Q}$ for any two plaquettes (Eq. (86) is printed for comb-like unions of plaquettes) → Eq. (86) for $P\cup Q$ with a valid boundary weight of $P\cup Q$; reason: when $P,Q$ are far apart the network factorizes and $\tilde\kappa_{\partial P}\otimes\tilde\kappa_{\partial Q}$ is valid
--   - reading: 'the ground-state projections satisfy the intersection property' → $\operatorname{Im}Q_\Lambda=\bigcap_{P\subseteq\Lambda}\operatorname{Im}Q_P$; reason: the standard meaning of the intersection property
--   - encoding: $\prod_{P\subseteq\Lambda}Q_P$ → the product over an enumeration of the plaquettes of $\Lambda$; reason: the factors commute by part (1), so the order does not matter
--   - encoding: $Q_\Lambda=\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ with any valid $\tilde\kappa_{\partial\Lambda}$ (Eq. (86)) → $Q_\Lambda$ built with a fixed valid choice `kappaChoice Λ`; reason: the paper allows any valid choice; existence of one is Remark 3.4.7
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 31, Lemma 3.6.3

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Lemma 3.6.3. (1) For any two plaquettes `P, Q`, `Q_{P ∪ Q} = Q_P ∘ Q_Q` (on `H_{P ∪ Q}`); in
particular the local terms `Q_P^⊥ = 1 - Q_P` commute pairwise (on any `H_Λ` containing both).
(2) For a comb-like `Λ` that is a union of plaquettes, `Q_Λ = ∏_{P ⊆ Λ} Q_P`, and the
ground-state projections have the intersection property `Im Q_Λ = ⋂_{P ⊆ Λ} Im Q_P`. -/
theorem lemma_3_6_3 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) :
    (∀ z z' : Site,
      P.QTN Φ (plaq z ∪ plaq z') =
        ext (plaq z ∪ plaq z') (P.QTN Φ (plaq z)) * ext (plaq z ∪ plaq z') (P.QTN Φ (plaq z'))) ∧
    (∀ (Λ : Finset Site) (z z' : Site), plaq z ⊆ Λ → plaq z' ⊆ Λ →
      Commute (1 - ext Λ (P.QTN Φ (plaq z))) (1 - ext Λ (P.QTN Φ (plaq z')))) ∧
    (∀ Λ : Finset Site, IsCombLike (Λ : Set Site) → IsUnionOfPlaquettes Λ →
      P.QTN Φ Λ = ((plaqAnchors Λ).toList.map fun z => ext Λ (P.QTN Φ (plaq z))).prod ∧
      LinearMap.range (Matrix.toLin' (P.QTN Φ Λ)) =
        ⨅ z ∈ plaqAnchors Λ, LinearMap.range (Matrix.toLin' (ext Λ (P.QTN Φ (plaq z))))) := by sorry

end HaagDuality2D
