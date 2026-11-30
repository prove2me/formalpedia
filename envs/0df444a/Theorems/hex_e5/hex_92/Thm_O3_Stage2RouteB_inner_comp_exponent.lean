-- Prove2me | Theorems.hex_e5.hex_92.Thm_O3_Stage2RouteB_inner_comp_exponent
-- name    : O3.Stage2RouteB.inner_comp_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:20:56.773827+00:00
-- url     : https://prove2.me/theorems/e5926a82-3bfe-5048-badf-661760c16d57
-- title:
--   Stage2 Route B: inner comp exponent
-- statement:
--   The Stage2 Route B construction uses the inner comp exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage2RouteB.lean#L351-L354
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage2RouteB.lean#L351-L354

import Definitions.hex_56.hex_bd.Def_O3_Geometry
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
set_option autoImplicit true
open scoped BigOperators
open O3 O3.Stage2RouteB

theorem O3.Stage2RouteB.inner_comp_exponent {p : ℝ} (hp : 1 < p) :
    (p - 1) * (conjugateExponent p - 2) + (p - 2) = 0 := by sorry
