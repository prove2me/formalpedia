-- Prove2me | Theorems.hex_e7.hex_3f.Thm_KeylQIT_Capacity_eq_6_12
-- name    : KeylQIT.Capacity.eq_6_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:23:45.177383+00:00
-- url     : https://prove2.me/theorems/e73ff8cc-78f5-5cf1-a564-e070bd1a4041
-- title:
--   Equation (6.12) (quantum capacity at most classical capacity) — C_q(T) ≤ C_c(T)
-- statement:
--   For every channel $T:\mathcal A_1\to\mathcal A_2$ between finite dimensional observable algebras, $$C_q(T)\le C_c(T).$$
--
--   Notation (Keyl, Section 6.1): an observable algebra is a unital *-subalgebra $\mathcal A\subset\mathcal B(\mathbb C^d)$; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1) with operator norms; for channels $T:\mathcal A_1\to\mathcal A_2$ and $S:\mathcal B_1\to\mathcal B_2$, $\Delta(T,S)=\inf_{E,D}\|ETD-S\|_{cb}$ over channels $E:\mathcal A_2\to\mathcal B_2$, $D:\mathcal B_1\to\mathcal A_1$ (6.2); $c\ge0$ is achievable if $\Delta(T^{\otimes M_j},S^{\otimes N_j})\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (6.3); $C(T,S)\in[0,\infty]$ is the supremum of achievable rates, $C(T,\mathcal B)=C(T,\mathrm{Id}_{\mathcal B})$, $C_c(T)=C(T,\mathcal C_2)$, $C_q(T)=C(T,\mathcal M_2)$ (6.11), with $\mathcal M_d=\mathcal B(\mathbb C^d)$ and $\mathcal C_d=\mathcal C(\{1,\dots,d\})$ the diagonal matrices (6.4).
--
--   Differences from the source:
--   - encoding: finite dimensional observable algebra A ⊂ B(ℂ^d) (closed unital *-subalgebra, p. 11), H = ℂ^d → StarSubalgebra ℂ (Matrix ι ι ℂ) for a finite nonempty index type ι; reason: closedness is automatic in finite dimension; ι nonempty excludes only the zero space, where B(H) = {0} has no states (2.1); same instances
--   - encoding: linear map T : A → B defined on the observable algebra A → linear map Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ with IsChannel A B T (T(A) ⊆ B, completely positive on A, T(𝟙) = 𝟙); reason: every linear map on A extends to the ambient matrix algebra, and cb-norms, the channel property and tensor powers on A^{⊗M} use only the values on A; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
--   - encoding: C_d = C({1, …, d}) → diagonal matrices in B(ℂ^d) (classicalAlg d); reason: the book identifies elements of C_d with diagonal matrices (p. 89); same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (6.12) (quantum capacity at most classical capacity), p. 80

import Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic

open scoped ENNReal NNReal

namespace KeylQIT.Capacity

/-- Keyl, arXiv:quant-ph/0202122v1, Equation (6.12) (quantum capacity at most classical
capacity), p. 80: for every channel `T : A₁ → A₂` between finite dimensional observable
algebras, `C_q(T) ≤ C_c(T)`. -/
theorem eq_6_12 {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (hT : IsChannel A₁ A₂ T) :
    quantumCapacity A₁ A₂ T ≤ classicalCapacity A₁ A₂ T := by sorry

end KeylQIT.Capacity
