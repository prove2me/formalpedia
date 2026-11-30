-- Prove2me | Theorems.hex_e5.hex_e1.Thm_IDPDilation_dilation_eq_scaled_rhs
-- name    : IDPDilation.dilation_eq_scaled_rhs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:45:11.213082+00:00
-- url     : https://prove2.me/theorems/e5e1f8fa-3cb0-5af6-9b03-a16ba6b360d7
-- title:
--   Definition 4 identity: $M\cdot\{x\ge0:Ax=b\}=\{x\ge0:Ax=Mb\}$
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$, $b\in\mathbb Z^m$, and let $M$ be a positive integer. Then dilating the polyhedron $\{x\in\mathbb R^n_{\ge0}:Ax=b\}$ by $M$ is the same as scaling its right-hand side by $M$:
--
--   $$M\cdot\{x\in\mathbb R^n_{\ge0}:Ax=b\}=\{x\in\mathbb R^n_{\ge0}:Ax=M\,b\}.$$
--
--   This is the identity displayed in Definition 4 of Ligthart (a class of constraint matrices has the IDP after an $M$-dilation if '$M\cdot\{x\in\mathbb R^n_{\ge0}:Ax=b\}=\{x\in\mathbb R^n_{\ge0}:Ax=Mb\}$ has the IDP'). It lets every statement about dilated polyhedra be read as a statement about integer programs with right-hand side in $M\mathbb Z^m$.
--
--   **Formalization Note** The polyhedra are subsets of $\mathbb R^n$ with the integer matrix cast to the reals, and dilation is the pointwise scalar multiple of a set.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), Definition 4, p. 6: 'the polyhedron M · {x in R^n_{>=0} : Ax = b} = {x in R^n_{>=0} : Ax = M b} has the IDP for any m × n matrix A and integral vector b'.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem dilation_eq_scaled_rhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ) (hM : 0 < M)
    (b : Fin m → ℤ) :
    (M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b} =
    {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec ((M : ℤ) • b)} := by
  sorry

end IDPDilation
