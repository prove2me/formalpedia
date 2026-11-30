-- Prove2me | Theorems.hex_f5.hex_91.Thm_O3_Stage3Anchor_anchorNormingVector_eq_inv_smul_dualityMap
-- name    : O3.Stage3Anchor.anchorNormingVector_eq_inv_smul_dualityMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:44.291777+00:00
-- url     : https://prove2.me/theorems/f591388e-b96a-5f2a-919e-e7eb19e2b140
-- title:
--   Stage3 Anchor: anchor Norming Vector eq inv smul duality Map
-- statement:
--   The explicit source vector is exactly `J_q(g) / ||g||_q`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L70-L82
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L70-L82

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.anchorNormingVector_eq_inv_smul_dualityMap {q : ℝ} (hq : 1 < q)
    {d : ℕ} (g : Vec d) (hg : g ≠ 0) :
    anchorNormingVector q g = (lpNorm q g)⁻¹ • dualityMap q g := by sorry
