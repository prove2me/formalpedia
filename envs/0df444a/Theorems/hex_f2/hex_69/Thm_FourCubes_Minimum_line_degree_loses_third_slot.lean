-- Prove2me | Theorems.hex_f2.hex_69.Thm_FourCubes_Minimum_line_degree_loses_third_slot
-- name    : FourCubes.Minimum.line_degree_loses_third_slot
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:48:07.060463+00:00
-- url     : https://prove2.me/theorems/f269e88e-4336-53dc-8b3c-e2a4d383a8c5
-- title:
--   A linear factor loses a third multidegree slot
-- statement:
--   Let c,l:Fin 6→N have c_k+l_k=0 at i,j and 1 elsewhere. If c has a positive coordinate, then l vanishes at i and j and at some k distinct from both.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumCotangent.lean#L89-L111

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent

set_option autoImplicit false

namespace FourCubes.Minimum

variable {K A V : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]

















/-- In a product of the line multidegree, the U-degree-zero factor must
use a slot outside the line. The U-linear factor loses that slot as well
as the two line slots. -/
theorem line_degree_loses_third_slot {i j : Fin 6}
    (constantWeight linearWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + linearWeight k =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k) :
    linearWeight i = 0 ∧ linearWeight j = 0 ∧
      ∃ k, k ≠ i ∧ k ≠ j ∧ linearWeight k = 0 := by sorry

end FourCubes.Minimum
