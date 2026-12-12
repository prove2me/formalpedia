-- Prove2me | Theorems.hex_e9.hex_75.Thm_SubspaceTheorem_fixed_weight_penultimate_hyperplanes_finite
-- name    : SubspaceTheorem.fixed_weight_penultimate_hyperplanes_finite
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-28T15:12:45.071176+00:00
-- url     : https://prove2.me/theorems/e9754e80-116f-513f-94fe-1c1750bb86f9
-- title:
--   Finiteness of Penultimate Hyperplanes for Fixed Zero-Sum S-Adic Weights
-- statement:
--   Let $N \ge 2$, let $S$ be a finite set of primes, and let $L_\infty \in M_N(\mathbb{R})$ and $L_p \in M_N(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices with $\mathbb{Q}$-algebraic entries. Let $e_{i,\infty}, e_{i,p} \in \mathbb{Q}$ satisfy the exact zero-sum condition
--
--   $$\sum_{i=0}^{N-1} e_{i,\infty} + \sum_{p \in S} \sum_{i=0}^{N-1} e_{i,p} = 0,$$
--
--   and let $\delta > 0$. Then there exist a threshold $Q_0 \ge 2$ and a finite collection $\mathcal{H}$ of proper $\mathbb{Q}$-subspaces of $\mathbb{Q}^N$ such that for every integer scale $Q \ge Q_0$ and every linearly independent $(N-1)$-tuple $\mathbf{w}_0, \dots, \mathbf{w}_{N-2} \in \mathbb{Z}[1/S]^N$ satisfying
--
--   $$|(L_\infty \mathbf{w}_j)_i| \le Q^{-\delta} Q^{e_{i,\infty}}, \qquad \|(L_p \mathbf{w}_j)_i\|_p \le Q^{e_{i,p}} \quad (p \in S),$$
--
--   the hyperplane $\operatorname{span}_{\mathbb{Q}}\{\mathbf{w}_0, \dots, \mathbf{w}_{N-2}\}$ belongs to $\mathcal{H}$.
--
--   This is the core fixed-weight auxiliary-polynomial theorem of Schlickewei and Schmidt: combining Liouville bounds over the finite algebraic coefficient fields $K_v$, Siegel's lemma for multihomogeneous polynomials, Roth's multilinear index theorem, and the product formula on $\mathbb{Z}[1/S] \setminus \{0\}$ rules out infinitely many distinct hyperplanes at rapidly separating scales.
--
--   **Formalization Note** $S$-integrality uses `IsSIntVec` from `Definitions.Def_SubspaceTheorem_compound_lattice`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Lecture Notes in Mathematics 785, Springer, 1980, Chapter VI (§§5–8, Theorem 3A); H. P. Schlickewei, Arch. Math. 29 (1977), 267–270; E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge, 2006, Chapter 7 (§§7.3–7.5).

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

set_option autoImplicit false

namespace SubspaceTheorem

theorem fixed_weight_penultimate_hyperplanes_finite
    (N : ℕ) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin N → ℚ) (e_p : ℕ → Fin N → ℚ)
    (hsum : (∑ i : Fin N, e_inf i) + (∑ p ∈ S, ∑ i : Fin N, e_p p i) = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Q0 : ℕ) (ℋ : Finset (Submodule ℚ (Fin N → ℚ))),
      2 ≤ Q0 ∧
      (∀ H ∈ ℋ, H ≠ ⊤) ∧
      ∀ (Q : ℕ), Q0 ≤ Q → ∀ (w : Fin (N - 1) → Fin N → ℚ),
        LinearIndependent ℚ w →
        (∀ j : Fin (N - 1), IsSIntVec S (w j)) →
        (∀ j : Fin (N - 1), ∀ i : Fin N,
          |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ (Q : ℝ) ^ (-δ) * (Q : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j : Fin (N - 1), ∀ i : Fin N,
            ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        Submodule.span ℚ (Set.range w) ∈ ℋ := by
  sorry

end SubspaceTheorem
