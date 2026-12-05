-- Prove2me | Theorems.hex_ee.hex_de.Thm_WeilConjectures_Tsen_exists_ne_zero_common_zero
-- name    : WeilConjectures.Tsen.exists_ne_zero_common_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:48.625155+00:00
-- url     : https://prove2.me/theorems/eede67a2-143c-5a79-8afc-dd90892ab25c
-- title:
--   Fewer homogeneous forms than variables have a common nonzero zero over an algebraically closed field
-- statement:
--   Let $k$ be algebraically closed and $f_1,\dots,f_R\in k[X_1,\dots,X_N]$ homogeneous of positive degrees with $R<N$. There is a nonzero $x\in k^N$ with $f_i(x)=0$ for all $i$.
-- source:
--   Standard (Krull's height theorem and the Nullstellensatz). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open MvPolynomial
variable {k : Type} [Field k] {N : ℕ}

theorem WeilConjectures.Tsen.exists_ne_zero_common_zero [IsAlgClosed k] {R : ℕ} (f : Fin R → MvPolynomial (Fin N) k)
    (hf : ∀ i, ∃ d, 0 < d ∧ (f i).IsHomogeneous d) (hR : R < N) :
    ∃ x : Fin N → k, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by sorry
