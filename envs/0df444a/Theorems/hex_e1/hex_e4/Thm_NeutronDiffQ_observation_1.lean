-- Prove2me | Theorems.hex_e1.hex_e4.Thm_NeutronDiffQ_observation_1
-- name    : NeutronDiffQ.observation_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:55.468206+00:00
-- url     : https://prove2.me/theorems/e1e4b1df-c232-5b43-952e-9e21ef6e3902
-- title:
--   Observation 1 (corrected: odd rows for $x\in\{0,\dots,n_l\}$) — the 1D one-level interpolation operator
-- statement:
--   Let $n_l=2^l-1$ and extend vectors $u\in\mathbb R^{n_l}$ (1-indexed) by the ghost entries $u_0=u_{n_l+1}=0$ (Definition 9). The 1D interpolation operator $I^1_{l\to l+1}$ satisfies, for every $u\in\mathbb R^{n_l}$,
--   $$(I^1_{l\to l+1}u)_{2x}=u_x\quad(x\in\{1,\dots,n_l\}),\qquad (I^1_{l\to l+1}u)_{2x+1}=\frac{u_x+u_{x+1}}2\quad(x\in\{0,1,\dots,n_l\}).$$
--   In matrix form, $I^1_{l\to l+1}$ is the $n_{l+1}\times n_l$ matrix (77) whose column $x$ has the entries $1/2,\,1,\,1/2$ in rows $2x-1,\,2x,\,2x+1$ and zeros elsewhere.
--
--   A coarse hat function is a fine hat function at its node plus half of each neighbouring one; this observation is the input to the norm bound of Lemma 8.
--
--   Differences from the source:
--   - correction: (76): odd rows (I u)_{2x+1} = (u_x + u_{x+1})/2 for x ∈ {0, 1, …, n_l − 1} → x ∈ {0, 1, …, n_l}; reason: the printed range misses the last row 2n_l + 1 = n_{l+1}; the matrix (77) (last column ends with 1/2 in the last row), the ghost convention u_{n_l+1} = 0 of Definition 9 and the proof of Lemma 8 (odd rows summed over i = 0, …, 2^l − 1 = n_l) all include it
--   - reading: the level l is left implicit → 1 ≤ l; reason: Definition 9 counts grid levels from l = 1 (N^(d)_L = Σ_{l=1}^L n^d_l, h = 2^{-l}); level 0 has no interior node
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Observation 1, p. 19

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix

namespace NeutronDiffQ

/-- **Observation 1** (arXiv:2604.05098v2, p. 19; 1D interpolation operator for one level),
with the odd-row range corrected to `x ∈ {0, 1, …, n_l}`. For every `u ∈ ℝ^{n_l}`
(`n_l = 2^l − 1`, 1-indexed with ghost entries `u_0 = u_{n_l+1} = 0`):
1. `(I^1_{l→l+1} u)_{2x} = u_x` for `x ∈ {1, …, n_l}`;
2. `(I^1_{l→l+1} u)_{2x+1} = (u_x + u_{x+1})/2` for `x ∈ {0, …, n_l}`;
3. (matrix form (77)) column `x` of the `n_{l+1} × n_l` matrix `I^1_{l→l+1}` has the entries
   `1/2, 1, 1/2` in rows `2x − 1, 2x, 2x + 1` and `0` elsewhere (1-indexed rows and columns). -/
theorem observation_1 (l : ℕ) (hl : 1 ≤ l) :
    (∀ u : Fin (2 ^ l - 1) → ℝ,
      (∀ x : ℕ, 1 ≤ x → x ≤ 2 ^ l - 1 → ghost (interp1 l (l + 1) *ᵥ u) (2 * x) = ghost u x) ∧
      (∀ x : ℕ, x ≤ 2 ^ l - 1 →
        ghost (interp1 l (l + 1) *ᵥ u) (2 * x + 1) = (ghost u x + ghost u (x + 1)) / 2)) ∧
    ∀ (p : Fin (2 ^ (l + 1) - 1)) (x : Fin (2 ^ l - 1)),
      interp1 l (l + 1) p x =
        if (p : ℕ) + 1 = 2 * ((x : ℕ) + 1) then 1
        else if (p : ℕ) + 1 + 1 = 2 * ((x : ℕ) + 1) ∨ (p : ℕ) + 1 = 2 * ((x : ℕ) + 1) + 1 then 1 / 2
        else 0 := by sorry

end NeutronDiffQ
