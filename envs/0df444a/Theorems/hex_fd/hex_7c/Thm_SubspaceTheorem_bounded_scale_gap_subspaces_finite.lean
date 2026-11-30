-- Prove2me | Theorems.hex_fd.hex_7c.Thm_SubspaceTheorem_bounded_scale_gap_subspaces_finite
-- name    : SubspaceTheorem.bounded_scale_gap_subspaces_finite
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-28T15:12:44.897402+00:00
-- url     : https://prove2.me/theorems/fd7ca8e7-80d2-5ca8-9575-4e778e6cb8ac
-- title:
--   Finiteness of S-Adic Davenport Gap Subspaces Over Bounded Scales
-- statement:
--   Let $n \ge 2$, let $S$ be a finite set of primes, and let $L_\infty \in M_n(\mathbb{R})$ and $L_p \in M_n(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices with rational weights $e_{i,\infty}, e_{i,p}$ satisfying $\sum_{i=0}^{n-1} e_{i,\infty} + \sum_{p \in S}\sum_{i=0}^{n-1} e_{i,p} \le -\eta < 0$. Set $\tilde{e}_i = e_{i,\infty} + E_{\mathrm{exc}}/n$ so the shifted weights balance to zero. Fix any integer interval $[H_1, Q_{\max})$ ($H_1 \ge 2$) and constants $C_0, c_1, \delta_1 > 0$.
--
--   Then there exists a finite set $T_{\mathrm{small}}$ of proper $\mathbb{Q}$-subspaces of $\mathbb{Q}^n$ such that for every integer scale $Q \in [H_1, Q_{\max})$ and every linearly independent $S$-adic basis $\mathbf{v}_0, \dots, \mathbf{v}_{n-1} \in \mathbb{Z}[1/S]^n$ with $0 < \lambda_0 \le \dots \le \lambda_{n-1}$, $\prod_j \lambda_j \le C_0$, $\lambda_k > Q^{-\eta/n}$, $\lambda_k / \lambda_{k-1} \ge c_1 Q^{\delta_1}$, and $S$-adic bounds $|(L_\infty \mathbf{v}_j)_i| \le \lambda_j Q^{\tilde{e}_i}$, $\|(L_p \mathbf{v}_j)_i\|_p \le Q^{e_{i,p}}$, the subspace $\operatorname{span}_{\mathbb{Q}}\{\mathbf{v}_0, \dots, \mathbf{v}_{k-1}\}$ is contained in some $V \in T_{\mathrm{small}}$.
--
--   Because the $S$-adic lattice $\Lambda(Q)$ is discrete at every fixed scale $Q$, $\lambda_0$ has a positive minimum $\lambda_{\min}(Q) > 0$, forcing $\lambda_j \le C_0 / \lambda_{\min}(Q)^{n-1}$ and restricting all candidate basis vectors over the finite range $H_1 \le Q < Q_{\max}$ to a finite set.
--
--   **Formalization Note** Membership in $\mathbb{Z}[1/S]^n$ uses `IsSIntVec` from `Definitions.Def_SubspaceTheorem_compound_lattice`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Springer, 1980, Chapter VI; E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge, 2006, Chapter 7 (§7.3).

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

set_option autoImplicit false

namespace SubspaceTheorem

theorem bounded_scale_gap_subspaces_finite
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 Q_max : ℕ) (hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T_small : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T_small, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q → Q < Q_max →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, IsSIntVec S (v j)) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          ∃ V ∈ T_small, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  sorry

end SubspaceTheorem
