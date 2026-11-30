-- Prove2me | Theorems.hex_ed.hex_54.Thm_Nikodym_LowerBound_mem_homogenization_iff
-- name    : Nikodym.LowerBound.mem_homogenization_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:37:33.716311+00:00
-- url     : https://prove2.me/theorems/ed54f4e9-5c7f-5f32-8ea8-de47b411a9bf
-- title:
--   Lower Bound: mem homogenization iff
-- statement:
--   Blueprint A05: a form `G` lies in `Iʰ` iff `dehom G ∈ I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L261-L264
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L261-L264

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}

theorem Nikodym.LowerBound.mem_homogenization_iff {t : ℕ} {G : MvPolynomial (Fin (d + 1)) K} (hG : G.IsHomogeneous t)
    (I : Ideal (MvPolynomial (Fin d) K)) : G ∈ homogenization I ↔ dehom G ∈ I := by sorry
