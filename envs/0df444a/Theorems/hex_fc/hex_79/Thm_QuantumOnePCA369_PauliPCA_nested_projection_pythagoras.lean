-- Prove2me | Theorems.hex_fc.hex_79.Thm_QuantumOnePCA369_PauliPCA_nested_projection_pythagoras
-- name    : QuantumOnePCA369.PauliPCA.nested_projection_pythagoras
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:48.546141+00:00
-- url     : https://prove2.me/theorems/fc79f4ac-ca6e-56a6-bbbf-b9a69a44d212
-- title:
--   $\|(I-P)v\|^2=\|(I-Q)v\|^2+\|(Q-P)v\|^2$ for projections $P\preceq Q$ (eq. (5), Lemma 4.3)
-- statement:
--   Let $P$ and $Q$ be orthogonal projections on $\mathbb C^N$ with $P\preceq Q$, expressed as $P^\dagger=P$, $Q^\dagger=Q$, $Q^2=Q$ and $QP=P$. Then for every $v\in\mathbb C^N$:
--
--   1. $\|(I-P)v\|^2=\|(I-Q)v\|^2+\|(Q-P)v\|^2$;
--   2. $Q-P=(I-P)Q$.
--
--   In the proof of Lemma 4.3, $P=\Pi_s$ is the pruned subspace and $Q=\tilde\Pi_s$ the candidate subspace containing it. Part 1 is the first equality of (5): the residual $r_s=\|(I-\Pi_s)\psi_s\|^2$ splits into the residual outside the candidate subspace and the loss from pruning. Part 2 rewrites the pruning loss as $\|(I-\Pi_s)\tilde\Pi_s\psi_s\|^2$, the form that Lemma 4.2 bounds.
--
--   **Formalization Note** Squared norms are written as `star w ⬝ᵥ w`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16), eq. (5): "Moreover, $r_s=\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\|(\tilde\Pi_s-\Pi_s)|\psi_s\rangle\|_2^2=r_{s0}+r_{s1}+\|(I-\Pi_s)\tilde\Pi_s|\psi_s\rangle\|_2^2$", where $\Pi_s=U_sU_s^\dagger\preceq\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$ (the pruned subspace lies inside the candidate subspace).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem nested_projection_pythagoras :
    ∀ {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ), Pᴴ = P → Qᴴ = Q → Q * Q = Q → Q * P = P → ∀ (v : Fin N → ℂ), star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = star ((1 - Q) *ᵥ v) ⬝ᵥ ((1 - Q) *ᵥ v) + star ((Q - P) *ᵥ v) ⬝ᵥ ((Q - P) *ᵥ v) ∧ Q - P = (1 - P) * Q := by sorry

end QuantumOnePCA369.PauliPCA
