-- Prove2me | Theorems.hex_ec.hex_57.Thm_DiamondNorm_bddAbove_diamondSet
-- name    : DiamondNorm.bddAbove_diamondSet
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:11:20.680695+00:00
-- url     : https://prove2.me/theorems/ec57b234-0f8c-5f46-a0cf-91a971f9c396
-- title:
--   The diamond-norm supremum is over a bounded set
-- statement:
--   For a difference $T_0 - T_1$ of two completely positive maps, the set whose supremum defines the
--   (input-stabilized) diamond norm,
--   $$ \bigl\{\, \|(\mathrm{id} \otimes (T_0 - T_1))(X)\|_1 \;:\; \|X\|_1 \leq 1 \,\bigr\}, $$
--   is bounded above.
--
--   This is what makes the defining supremum a genuine least upper bound rather than the junk value a
--   conditionally complete lattice assigns to an unbounded set, so it is the prerequisite for deriving
--   anything at all from a diamond-norm hypothesis.
-- source:
--   Derived statements, proved here, about the input-stabilized rectangular diamond norm of arXiv:2609.30762v1, PDF pp.4-5 as frozen in this intake. The defining supremum is over a set that must be shown bounded before anything can be derived from a diamond-norm hypothesis; these statements establish that for a difference of completely positive maps and record the resulting comparison.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_64.hex_d8.Def_QAlgorithms_Papers_Independent_Information100_P69

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius

noncomputable section

namespace DiamondNorm

theorem bddAbove_diamondSet {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T0 T1 : Superop A B) (h0 : CP T0) (h1 : CP T1) :
    BddAbove {v : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ, traceNorm X ≤ 1 ∧
      v = traceNorm (idTensorSuperop (R := A) (T0 - T1) X)} := by
  sorry

end DiamondNorm
