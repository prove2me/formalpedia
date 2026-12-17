-- Prove2me | Theorems.hex_e0.hex_80.Thm_AtomicOrbitalSim_lemma_13
-- name    : AtomicOrbitalSim.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:59.31385+00:00
-- url     : https://prove2.me/theorems/e080840c-a843-5537-9378-54c13c76d66e
-- title:
--   Lemma 13: $S\in\mathcal D(\zeta,\beta,\delta)\Rightarrow S^k\in\mathcal D(\zeta',\beta R(\zeta')^{k-1},\delta)$, $k\ge1$ (corrected: $R(\zeta')=L\beta(1+c(\zeta-\zeta',\delta,d))$)
-- statement:
--   Let $d,L\ge1$, $\zeta,\beta,\delta>0$, $\zeta'\in(0,\zeta)$, let $r_1,\dots,r_n\in\mathbb R^d$ satisfy $\min_{I\ne J}|r_I-r_J|\ge\delta$, and let $S$ be a block matrix with $L\times L$ blocks (entries in $\mathbb R$ or $\mathbb C$) with $\|S_{IJ}\|_F\le L\beta e^{-\zeta|r_I-r_J|}$ for all $I,J$ (so $S\in\mathcal D(\zeta,\beta,\delta)$). Put $R(\zeta')=L\beta\,(1+c(\zeta-\zeta',\delta,d))$ with $c(\zeta,\delta,d)=2d!(6/(\delta\zeta))^d$. Then for every $k\ge1$ and all $I,J$,
--   $$\|(S^k)_{IJ}\|_F\le L\beta R(\zeta')^{k-1}e^{-\zeta'|r_I-r_J|},$$
--   i.e. $S^k\in\mathcal D(\zeta',\beta R(\zeta')^{k-1},\delta)$, witnessed by the same points.
--
--   Differences from the source:
--   - correction: R(ζ') = Lβ c(ζ − ζ', δ, d) → R(ζ') = Lβ (1 + c(ζ − ζ', δ, d)); reason: the printed lemma is false: n = 1, L = 1, d = 1, S = (β), k = 2, (ζ − ζ')δ = 100 gives c = 0.12 and ‖S²‖_F = β² > Lβ·R(ζ') = 0.12 β²; the proof's sum Σ_M e^{−(ζ−ζ')|r_I − r_M|} contains the term M = I, equal to 1 and not covered by (12) (DISPROOF.md); with the extra 1 the printed induction goes through
--   - generalization: S^k ∈ D(ζ', βR(ζ')^{k−1}, δ) (some δ-separated points) → the decay bound for S^k relative to the same points r that witness S ∈ D(ζ, β, δ); reason: it implies the existential conclusion of Definition 12; the hypothesis S ∈ D(ζ, β, δ) supplies such points
--   - generalization: block matrices (field unspecified) → entries in any RCLike field 𝕜 (ℝ or ℂ); reason: the Frobenius norm (Σ|a_ij|²)^{1/2} of p. 11 is defined for both; the Gram matrix is the real case
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Lemma 13, p. 11

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fe.hex_79.Def_AtomicOrbitalSim_DecayClass

set_option autoImplicit false

namespace AtomicOrbitalSim

/-- Lemma 13 (arXiv:2610.00950v1, p. 11), corrected: `R(ζ') = Lβ(1 + c(ζ − ζ', δ, d))` in place of
the printed `Lβ c(ζ − ζ', δ, d)`. Let `S` (with `L × L` blocks, entries in `ℝ` or `ℂ`) satisfy
`‖S_{IJ}‖_F ≤ Lβ e^{−ζ|r_I − r_J|}` for points `r_1, …, r_n ∈ ℝ^d` with
`min_{I ≠ J} |r_I − r_J| ≥ δ` (so `S ∈ D(ζ, β, δ)`). Then for every `ζ' ∈ (0, ζ)` and every `k ≥ 1`,
`‖(S^k)_{IJ}‖_F ≤ L β R(ζ')^{k−1} e^{−ζ'|r_I − r_J|}` for the same points, i.e.
`S^k ∈ D(ζ', β R(ζ')^{k−1}, δ)`, where `c(ζ, δ, d) = 2 d! (6/(δζ))^d`. -/
theorem lemma_13 {𝕜 : Type*} [RCLike 𝕜] (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (ζ β δ ζ' : ℝ)
    (hζ : 0 < ζ) (hβ : 0 < β) (hδ : 0 < δ) (hζ'0 : 0 < ζ') (hζ' : ζ' < ζ) (n : ℕ)
    (r : Fin n → EuclideanSpace ℝ (Fin d)) (hsep : IsSeparated r δ)
    (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (hS : DecayBound r ζ β S)
    (k : ℕ) (hk : 1 ≤ k) :
    DecayBound r ζ' (β * ((L : ℝ) * β * (1 + cDecay (ζ - ζ') δ d)) ^ (k - 1)) (S ^ k) := by sorry

end AtomicOrbitalSim
