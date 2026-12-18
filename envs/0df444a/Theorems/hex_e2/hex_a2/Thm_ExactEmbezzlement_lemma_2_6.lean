-- Prove2me | Theorems.hex_e2.hex_a2.Thm_ExactEmbezzlement_lemma_2_6
-- name    : ExactEmbezzlement.lemma_2_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:25.113407+00:00
-- url     : https://prove2.me/theorems/e2a26484-2350-562c-bf03-be6af4dba530
-- title:
--   Lemma 2.6 — adjoint actions, reducing subspaces, quasi-free identities and Cuntz relations
-- statement:
--   Let $(R,T,\psi)$ exactly embezzle $\varphi$ in $(M,M',H)$; let $P$, $P'$ be the support projections of the marginals $\omega$ on $M$ and $\omega'$ on $M'$, and $V_i=PR_{i0}^*P$, $W_j=P'T_{j0}^*P'$.
--
--   1. For $X\in M$, $Y\in M'$ and all $i,j$:
--   $$R_{ij}^*(Y\psi)=\delta_{j0}\tfrac1{\alpha_i}YT_{i0}\psi,\qquad T_{ij}^*(X\psi)=\delta_{j0}\tfrac1{\alpha_i}XR_{i0}\psi .$$
--   In particular $R_{i0}$ is uniquely determined on $PH$ and $T_{i0}$ on $P'H$; $PH$ is a reducing subspace for each $R_{i0}$ and $P'H$ for each $T_{i0}$.
--   2. For all $i,j$, $X\in M$, $Y\in M'$: $\omega(R_{i0}^*XR_{j0})=\omega(V_iXV_j^*)=\delta_{ij}\alpha_i^2\omega(X)$ and $\omega'(T_{i0}^*YT_{j0})=\omega'(W_iYW_j^*)=\delta_{ij}\alpha_i^2\omega'(Y)$.
--   3. $V_j^*V_j=\sum_iV_iV_i^*=P$ and $W_j^*W_j=\sum_iW_iW_i^*=P'$ for every $j$.
--
--   Differences from the source:
--   - reading: "R_{i0} is uniquely determined on PH and T_{i0} is uniquely determined on P′H" → every R′ with (R′, T, ψ) a bipartite protocol in (M, M′, H) has R′_{i0} = R_{i0} on PH, and every T′ with (R, T′, ψ) a protocol has T′_{i0} = T_{i0} on P′H; reason: by (2.2) and the proof, R_{i0} on the dense subspace M′ψ of PH is fixed by T and ψ, and symmetrically for T
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Lemma 2.6, p. 8 (PDF page 8)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Lemma 2.6 (arXiv:2605.22713v2, p. 8). `P`, `P'` are the support projections of the
marginals of `ψ` on `M` and on `M'`; `V_i = P R_{i0}^* P`, `W_j = P' T_{j0}^* P'` (operators on `H`).
(1) the adjoint actions (2.2); `R_{i0}` is uniquely determined on `PH` and `T_{i0}` on `P'H`
(by the other party's operators and `ψ`); `PH` reduces each `R_{i0}`, `P'H` each `T_{i0}`;
(2) the identities (2.3), (2.4); (3) `V_j^* V_j = Σ_i V_i V_i^* = P`, `W_j^* W_j = Σ_i W_i W_i^* = P'`. -/
theorem lemma_2_6 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    let P := supportProj (M : Set (H →L[ℂ] H)) ψ
    let P' := supportProj (M.commutant : Set (H →L[ℂ] H)) ψ
    let V : Fin d → H →L[ℂ] H := fun i => P * star (R i φ.zero) * P
    let W : Fin d → H →L[ℂ] H := fun j => P' * star (T j φ.zero) * P'
    -- (1), equation (2.2)
    (∀ X ∈ M, ∀ Y ∈ M.commutant, ∀ i j,
      star (R i j) (Y ψ) =
          (if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • Y (T i φ.zero ψ) else 0) ∧
        star (T i j) (X ψ) =
          (if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • X (R i φ.zero ψ) else 0)) ∧
    -- (1), uniqueness on `PH` and `P'H`
    (∀ R' : BlockMat d H, IsBipartite M φ R' T ψ →
      ∀ i, ∀ x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ, R' i φ.zero x = R i φ.zero x) ∧
    (∀ T' : BlockMat d H, IsBipartite M φ R T' ψ →
      ∀ i, ∀ x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ,
        T' i φ.zero x = T i φ.zero x) ∧
    -- (1), reducing subspaces
    (∀ i, ∀ x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ,
      R i φ.zero x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ ∧
        star (R i φ.zero) x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ) ∧
    (∀ i, ∀ x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ,
      T i φ.zero x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ ∧
        star (T i φ.zero) x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ) ∧
    -- (2), equations (2.3) and (2.4)
    (∀ X ∈ M, ∀ i j,
      marginal ψ (star (R i φ.zero) * X * R j φ.zero) = marginal ψ (V i * X * star (V j)) ∧
        marginal ψ (V i * X * star (V j)) =
          if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0) ∧
    (∀ Y ∈ M.commutant, ∀ i j,
      marginal ψ (star (T i φ.zero) * Y * T j φ.zero) = marginal ψ (W i * Y * star (W j)) ∧
        marginal ψ (W i * Y * star (W j)) =
          if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ Y else 0) ∧
    -- (3), Cuntz relations
    (∀ j, star (V j) * V j = P) ∧ (∑ i, V i * star (V i) = P) ∧
    (∀ j, star (W j) * W j = P') ∧ (∑ i, W i * star (W i) = P') := by sorry

end ExactEmbezzlement
