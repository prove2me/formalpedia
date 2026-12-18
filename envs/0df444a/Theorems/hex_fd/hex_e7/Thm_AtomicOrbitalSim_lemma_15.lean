-- Prove2me | Theorems.hex_fd.hex_e7.Thm_AtomicOrbitalSim_lemma_15
-- name    : AtomicOrbitalSim.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:00.552484+00:00
-- url     : https://prove2.me/theorems/fde774e6-32a9-52be-96e4-d6c8ab50368f
-- title:
--   Lemma 15: $S^{-1/2}\in\mathcal D(\tilde\zeta,\tilde\beta,\delta)$ with $\tilde\zeta,\tilde\beta$ independent of $n$ for $S\in\mathcal D(\zeta,\beta,\delta)$ with spectrum in $[A,B]$
-- statement:
--   Fix $d,L\ge1$, $\zeta,\beta,\delta>0$ and $B\ge A>0$. There are $\tilde\zeta,\tilde\beta>0$ independent of $n$ such that for every $n$, all points $r_1,\dots,r_n\in\mathbb R^d$ with $\min_{I\ne J}|r_I-r_J|\ge\delta$, and every Hermitian block matrix $S$ with $L\times L$ blocks (entries in $\mathbb R$ or $\mathbb C$) with $\|S_{IJ}\|_F\le L\beta e^{-\zeta|r_I-r_J|}$ (so $S\in\mathcal D(\zeta,\beta,\delta)$) and spectrum inside $[A,B]$ (so $S$ is strictly positive definite), the inverse square root satisfies $\|(S^{-1/2})_{IJ}\|_F\le L\tilde\beta e^{-\tilde\zeta|r_I-r_J|}$ for all $I,J$, i.e. $S^{-1/2}\in\mathcal D(\tilde\zeta,\tilde\beta,\delta)$, witnessed by the same points.
--
--   Differences from the source:
--   - generalization: S^{−1/2} ∈ D(ζ̃, β̃, δ) (some δ-separated points) → the decay bound for S^{−1/2} relative to the same points r that witness S ∈ D(ζ, β, δ); reason: it implies the existential conclusion of Definition 12
--   - generalization: block matrices (field unspecified) → entries in any RCLike field 𝕜 (ℝ or ℂ); reason: the Frobenius norm of p. 11 is defined for both; the Gram matrix is the real case
--   - encoding: S strictly positive definite with spectrum inside [A, B] → S Hermitian with A Σ|v_i|² ≤ Re⟨v, S v⟩ ≤ B Σ|v_i|² for all v; reason: for a Hermitian matrix the spectrum lies in [A, B] exactly when these Rayleigh bounds hold; A > 0 gives strict positive definiteness
--   - encoding: ζ̃, β̃ independent of n = dim(S)/L → ∃ ζ̃ β̃ after (𝕜, d, L, ζ, β, δ, A, B) and before n, the points and S; reason: the quantifier order is the content of 'independent of n'
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Lemma 15, p. 11

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fe.hex_79.Def_AtomicOrbitalSim_DecayClass

set_option autoImplicit false

namespace AtomicOrbitalSim

/-- Lemma 15 (arXiv:2610.00950v1, p. 11). Fix `d, L ≥ 1`, `ζ, β, δ > 0` and `B ≥ A > 0`. There are
decay parameters `ζ̃, β̃ > 0` independent of `n` such that for every `n`, all points
`r_1, …, r_n ∈ ℝ^d` with `min_{I ≠ J} |r_I − r_J| ≥ δ`, and every Hermitian `S` with `L × L` blocks
(entries in `ℝ` or `ℂ`) with `‖S_{IJ}‖_F ≤ Lβ e^{−ζ|r_I − r_J|}` (so `S ∈ D(ζ, β, δ)`) and spectrum
inside `[A, B]` (`A‖v‖² ≤ ⟨v, S v⟩ ≤ B‖v‖²`, so `S` is strictly positive definite), the inverse square
root satisfies `‖(S^{−1/2})_{IJ}‖_F ≤ L β̃ e^{−ζ̃|r_I − r_J|}` for the same points, i.e.
`S^{−1/2} ∈ D(ζ̃, β̃, δ)`. -/
theorem lemma_15 {𝕜 : Type*} [RCLike 𝕜] (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (ζ β δ A B : ℝ)
    (hζ : 0 < ζ) (hβ : 0 < β) (hδ : 0 < δ) (hA : 0 < A) (hAB : A ≤ B) :
    ∃ ζt βt : ℝ, 0 < ζt ∧ 0 < βt ∧
      ∀ (n : ℕ) (r : Fin n → EuclideanSpace ℝ (Fin d)), IsSeparated r δ →
        ∀ S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜, S.IsHermitian → DecayBound r ζ β S →
          (∀ v : Fin n × Fin L → 𝕜,
            A * ∑ i, ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ S.mulVec v) ∧
              RCLike.re (star v ⬝ᵥ S.mulVec v) ≤ B * ∑ i, ‖v i‖ ^ 2) →
          DecayBound r ζt βt (invSqrt S) := by sorry

end AtomicOrbitalSim
