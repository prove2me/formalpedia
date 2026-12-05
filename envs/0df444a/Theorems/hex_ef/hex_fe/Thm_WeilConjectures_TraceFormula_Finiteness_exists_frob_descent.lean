-- Prove2me | Theorems.hex_ef.hex_fe.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frob_descent
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_frob_descent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:10:06.117247+00:00
-- url     : https://prove2.me/theorems/effeff99-ec8c-510e-a2f8-528261401d6d
-- title:
--   Smoothness and étale boundary after a high Frobenius twist
-- statement:
--   Under the hypotheses of `exists_finset_descent` (without $L_p$), there is $e_0$ such that for $e\ge e_0$, over the Frobenius twist `FrobTw L e`, the integral closure of the base change is smooth and its quotient by the radical of $g$ is étale.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_49.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescent

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial TensorProduct
set_option backward.isDefEq.respectTransparency.types false
variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C]

theorem WeilConjectures.TraceFormula.Finiteness.exists_frob_descent [IsDomain C] [Algebra.Smooth L C] (g : L[X])
    (hgu : IsUnit (algebraMap L[X] C g))
    (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c)) :
    ∃ e0 : ℕ, ∀ e ≥ e0, letI := frobAlgebra L e
      Algebra.Smooth (FrobTw L e) (integralClosure (FrobTw L e)[X] (BC L C (FrobTw L e))) ∧
      Algebra.Etale (FrobTw L e) (integralClosure (FrobTw L e)[X] (BC L C (FrobTw L e)) ⧸
        (Ideal.span {algebraMap (FrobTw L e)[X] (integralClosure (FrobTw L e)[X]
          (BC L C (FrobTw L e))) (gE L (FrobTw L e) g)}).radical) := by sorry
