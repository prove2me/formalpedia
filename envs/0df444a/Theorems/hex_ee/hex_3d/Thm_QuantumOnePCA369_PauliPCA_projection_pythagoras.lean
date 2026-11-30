-- Prove2me | Theorems.hex_ee.hex_3d.Thm_QuantumOnePCA369_PauliPCA_projection_pythagoras
-- name    : QuantumOnePCA369.PauliPCA.projection_pythagoras
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:53:05.5912+00:00
-- url     : https://prove2.me/theorems/ee3d2891-2ac7-5041-9b86-2fbb9160769c
-- title:
--   $\|v\|^2=\langle v|\Pi|v\rangle+\|(I-\Pi)v\|^2$ for a projection $\Pi$ (proof of Lemma 4.3)
-- statement:
--   Let $\Pi$ be an orthogonal projection on $\mathbb C^N$, i.e. $\Pi^\dagger=\Pi$ and $\Pi^2=\Pi$. Then for every vector $v\in\mathbb C^N$,
--
--   $$\langle v,v\rangle=\langle v,\Pi v\rangle+\bigl\langle(I-\Pi)v,(I-\Pi)v\bigr\rangle ,$$
--
--   that is, $\|v\|^2=\langle v|\Pi|v\rangle+\|(I-\Pi)v\|^2$.
--
--   In the proof of Lemma 4.3 this splits the mass $\lambda\|\psi_s\|^2$ of the signal on prefix $s$ into the part captured by the current subspace $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$ and the residual $\lambda\|(I-\tilde\Pi_s)\psi_s\|^2$. This gives the displayed identity for $\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$.
--
--   **Formalization Note** Inner products are written as `star v ⬝ᵥ w`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): "Also observe that $\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)=\lambda\langle\psi_s|\tilde U_s\tilde U_s^\dagger|\psi_s\rangle+\lambda\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\operatorname{tr}(|s\rangle\langle s|\otimes I\nu)$" (the first two terms split $\lambda\|\psi_s\|^2$ along the projection $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem projection_pythagoras :
    ∀ {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ), Pᴴ = P → P * P = P → ∀ (v : Fin N → ℂ), star v ⬝ᵥ v = star v ⬝ᵥ (P *ᵥ v) + star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) := by sorry

end QuantumOnePCA369.PauliPCA
