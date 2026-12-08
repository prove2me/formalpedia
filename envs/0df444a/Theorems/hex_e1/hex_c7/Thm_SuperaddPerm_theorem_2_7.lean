-- Prove2me | Theorems.hex_e1.hex_c7.Thm_SuperaddPerm_theorem_2_7
-- name    : SuperaddPerm.theorem_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:28.608636+00:00
-- url     : https://prove2.me/theorems/e1c7fd44-0357-58ed-8d22-04c38470abdd
-- title:
--   Theorem 2.7 — Ching's controlled-unitary realization: $\pi^v_k$, $\pi^v_m$ are trace-preserving $*$-embeddings with free ranges generating a copy of $(M_k,\mathrm{tr}_k)*(M_m,\mathrm{tr}_m)$
-- statement:
--   Let $k,m\ge2$, let $(V,\varphi)$ be a tracial von Neumann algebra and let $(v_{\alpha,\beta})_{(\alpha,\beta)\in\Theta}$ be a free family of Haar unitaries in $V$. On $N(v)=B(\mathbb C^k\otimes\mathbb C^k)\bar\otimes B(\mathbb C^m\otimes\mathbb C^m)\bar\otimes V$ with its product trace, define $\pi^v_k(A)=(A\otimes I_k)\otimes I_{m^2}\otimes1$ and $\pi^v_m(B)=D(v)(I_{k^2}\otimes(B\otimes I_m)\otimes1)D(v)^*$ (Eqs. (77)-(79)). Then $\pi^v_k$ and $\pi^v_m$ are trace-preserving normal unital $*$-embeddings into $N(v)$; their ranges are freely independent; and
--
--   $$W^*(\pi^v_k(M_k),\pi^v_m(M_m))\cong(M_k,\mathrm{tr}_k)*(M_m,\mathrm{tr}_m)\qquad(80)$$
--
--   through a trace-preserving isomorphism carrying the two canonical free factors to the displayed ranges: $W^*(\pi^v_k(M_k),\pi^v_m(M_m))$ with the product trace is a model of the reduced free product, and every model $(A,\tau,\iota_k,\iota_m)$ is mapped onto it by a trace-preserving $*$-isomorphism $\Psi$ with $\Psi\circ\iota_k=\pi^v_k$, $\Psi\circ\iota_m=\pi^v_m$.
--
--   Differences from the source:
--   - reading: (M_k, tr_k) * (M_m, tr_m), the reduced tracial free product (66) → its characterization (p. 14): W*(π^v_k(M_k), π^v_m(M_m)) with the product trace is a model (trace-preserving unital *-embeddings, free ranges, generating), and every model is carried onto it by a trace-preserving *-isomorphism Ψ with Ψ ∘ ι_k = π^v_k, Ψ ∘ ι_m = π^v_m; reason: Mathlib has no reduced free product; the paper itself characterizes it up to trace-preserving isomorphism by this universal property
--   - encoding: normal *-embeddings, normal faithful tracial state, N(v) = B ⊗̄ B ⊗̄ V → unital *-homomorphisms of M_k, M_m (automatically normal); τ normal as τ(x) = ∑ ⟨v_n, x v_n⟩ with ∑‖v_n‖² < ∞; N(v) = operators on ℂ^{k²m²} ⊗ H with all blocks in V; von Neumann algebras as double commutants; reason: standard equivalent characterizations; same objects
--   - encoding: Hilbert spaces (of V and of every model of the free product) → Hilbert spaces in Lean's Type (universe 0); reason: universe convention only; Type holds Hilbert spaces of every cardinality, and the argument does not depend on the universe
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Theorem 2.7, p. 16

import Definitions.hex_d2.hex_61.Def_SuperaddPerm_OperatorAlgebra

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Theorem 2.7 (Controlled-unitary realization of the free product), arXiv:2608.25961v2, p. 16.
Let `k, m ≥ 2`, let `(V, φ)` be a tracial von Neumann algebra and `(v_{α,β})_{(α,β) ∈ Θ}` a free
family of Haar unitaries in `V`. On `N(v) = B(ℂ^k ⊗ ℂ^k) ⊗̄ B(ℂ^m ⊗ ℂ^m) ⊗̄ V` with its product
trace, the maps `π^v_k` and `π^v_m` of (78)-(79) are trace-preserving unital `*`-embeddings into
`N(v)`; their ranges are freely independent; and
`W*(π^v_k(M_k), π^v_m(M_m)) ≅ (M_k, tr_k) * (M_m, tr_m)` (80) through a trace-preserving
isomorphism carrying the two canonical free factors to the displayed ranges: the algebra
`W*(π^v_k(M_k), π^v_m(M_m))` with the product trace is a model of the reduced free product, and
every model `(A, τ, ι_k, ι_m)` is carried onto it by a trace-preserving `*`-isomorphism `Ψ` with
`Ψ ∘ ι_k = π^v_k` and `Ψ ∘ ι_m = π^v_m`. -/
theorem theorem_2_7 (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Set (H →L[ℂ] H)) (φ : (H →L[ℂ] H) → ℂ) (hV : IsVNAlg V) (hφ : IsTracialOn V 1 φ)
    (v : Theta k m → H →L[ℂ] H) (hvV : ∀ ξ, v ξ ∈ V) (hv : IsFreeHaarFamily φ v) :
    (IsUnitalStarHom (piVk (k := k) m H) ∧ Function.Injective (piVk (k := k) m H) ∧
      (∀ A, piVk m H A ∈ Nv k m V) ∧ ∀ A, prodTrace k m φ (piVk m H A) = ntr A) ∧
    (IsUnitalStarHom (piVm v) ∧ Function.Injective (piVm v) ∧
      (∀ B, piVm v B ∈ Nv k m V) ∧ ∀ B, prodTrace k m φ (piVm v B) = ntr B) ∧
    AreFree (prodTrace k m φ)
      (fun b : Bool => if b then Set.range (piVk (k := k) m H) else Set.range (piVm v)) ∧
    IsFreeProductModel k m (vnGen (Set.range (piVk (k := k) m H) ∪ Set.range (piVm v)))
      (prodTrace k m φ) (piVk m H) (piVm v) ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (A : Set (K →L[ℂ] K)) (τ : (K →L[ℂ] K) → ℂ)
      (ιk : Matrix (Fin k) (Fin k) ℂ → (K →L[ℂ] K)) (ιm : Matrix (Fin m) (Fin m) ℂ → (K →L[ℂ] K)),
      IsFreeProductModel k m A τ ιk ιm →
        ∃ Ψ : (K →L[ℂ] K) → (PiLp 2 (fun _ : I4 k m => H) →L[ℂ] PiLp 2 (fun _ : I4 k m => H)),
          IsTraceIso A τ (vnGen (Set.range (piVk (k := k) m H) ∪ Set.range (piVm v)))
            (prodTrace k m φ) Ψ ∧
          (∀ X, Ψ (ιk X) = piVk m H X) ∧ ∀ Y, Ψ (ιm Y) = piVm v Y := by sorry

end SuperaddPerm
