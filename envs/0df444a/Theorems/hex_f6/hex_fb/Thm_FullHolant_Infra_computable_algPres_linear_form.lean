-- Prove2me | Theorems.hex_f6.hex_fb.Thm_FullHolant_Infra_computable_algPres_linear_form
-- name    : FullHolant.Infra.computable_algPres_linear_form
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-17T06:49:15.750305+00:00
-- url     : https://prove2.me/theorems/f6fb1843-4451-5f09-a44b-cf8a9924840d
-- title:
--   Computability of fixed binary linear forms on exact algebraic presentations
-- statement:
--   Fix algebraic complex numbers $a$ and $b$. Represent a complex number by a nonzero polynomial with rational coefficients and a closed rectangle with rational endpoints that contains exactly one distinct complex root of that polynomial. Write $v(p)$ for the root represented by a valid presentation $p$.
--
--   There exists a total computable function $f$ on pairs of presentations such that for every valid pair $p,q$, its output is valid and
--   $$
--   v(f(p,q)) = a\,v(p)+b\,v(q).
--   $$
--   The function may depend on the two fixed coefficients. Its behavior on invalid inputs is unrestricted apart from totality. The input polynomial may be reducible, and its isolated root may be multiple or on the rectangle boundary.
--
--   This is a scalar arithmetic subproblem for the computable change of basis in Boolean Holant. For example, each of the two rows of the matrix $K$ defines such a linear form. No complexity bound is required.
-- source:
--   Liu, Meng and Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, https://arxiv.org/pdf/2610.00081, §F.2.4, p. F-7 (PDF p. 25), exact field arithmetic. This lemma specializes field arithmetic to a linear form and uses the platform's AlgPres convention, as needed for §F.2.6, Eq. (F.1).

import Mathlib
import Definitions.hex_d9.hex_c6.Def_Holant3Dich_AlgPres

namespace FullHolant.Infra
open Holant3Dich (AlgPres)
theorem computable_algPres_linear_form (a b : ℂ)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ f : AlgPres → AlgPres → AlgPres, Computable₂ f ∧
      ∀ p q : AlgPres, p.Valid → q.Valid →
        (f p q).Valid ∧ (f p q).val = a * p.val + b * q.val := by sorry
end FullHolant.Infra
