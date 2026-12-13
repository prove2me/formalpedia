-- Prove2me | Theorems.hex_e8.hex_82.Thm_Quartic_P_exact_profile
-- name    : Quartic.P_exact_profile
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T19:13:25.171826+00:00
-- url     : https://prove2.me/theorems/e88215cd-2d69-5af7-baf7-b9a86b856e8f
-- title:
--   Exact profile of Brox's v45 quartic (separable lemma)
-- statement:
--   The finite exact profile of Brox's v45 quartic P in 257 variables: 229 rows, total degree 4, 3679 support monomials, unit input^4 coefficient, content one, and coefficient bound 149^19366 attained. This is the separable profile lemma only; it does not assert that P defines the integers in Q. mvp593/math z-diophantine-in-q (Brox).
-- source:
--   mvp593/math z-diophantine-in-q (Apache-2.0; Max Petersen; polynomial/row-system data by José Brox, CC BY 4.0). Retargeted to Lean v4.33.1/Mathlib 0df444a (noncomputable exponent def).

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_20.hex_04.Def_QQuarticPolynomial
set_option maxRecDepth 16000
set_option autoImplicit false

namespace Quartic
open MvPolynomial

theorem P_exact_profile :
    v45Rows.length = 229 ∧
    P.totalDegree = 4 ∧
    P.support.card = 3679 ∧
    coeff (exponent [input, input, input, input]) P = 1 ∧
    (∀ z : Int, (∀ d, z ∣ coeff d P) → z = 1 ∨ z = -1) ∧
    (∀ d, |coeff d P| ≤ (149 : Int) ^ 19366) ∧
    (∃ d, |coeff d P| = (149 : Int) ^ 19366)  := by sorry

end Quartic
