-- Prove2me | Theorems.hex_e4.hex_bb.Thm_ProductObservables_jordanProduct_hermitian
-- name    : ProductObservables.jordanProduct_hermitian
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:07:07.458665+00:00
-- url     : https://prove2.me/theorems/e4bbcc24-db74-58e5-9c31-cb81058fed51
-- title:
--   Jordan product of observables is an observable
-- statement:
--   The Jordan product (AB+BA)/2 of two Hermitian matrices is Hermitian. The canonical commutative product of observables is again an observable.
-- source:
--   https://assumptionsofphysics.org/problems/012-ProductOfObservables

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs

namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem jordanProduct_hermitian (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (jordanProduct A B).IsHermitian := by sorry
end ProductObservables
