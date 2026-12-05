-- Prove2me | Theorems.hex_fb.hex_02.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_components
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_components
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:36.148276+00:00
-- url     : https://prove2.me/theorems/fb02f3e6-bc08-5354-9b18-77ef542c2ff3
-- title:
--   The norm on a finite product of finite algebras is the product of the norms
-- statement:
--   Let $A$ be a field and $B_i$ ($i$ in a finite set) finite commutative $A$-algebras. For $x=(x_i)\in\prod_iB_i$, $N_{\prod B_i/A}(x)=\prod_iN_{B_i/A}(x_i)$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped BigOperators

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_components {A : Type*} [Field A] :
    ∀ {ι : Type*} [Fintype ι] (B : ι → Type*) [∀ i, CommRing (B i)]
      [∀ i, Algebra A (B i)] [∀ i, Module.Finite A (B i)] (x : ∀ i, B i),
      Algebra.norm A x = ∏ i, Algebra.norm A (x i) := by sorry
