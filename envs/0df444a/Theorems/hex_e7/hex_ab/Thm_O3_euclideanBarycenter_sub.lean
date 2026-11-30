-- Prove2me | Theorems.hex_e7.hex_ab.Thm_O3_euclideanBarycenter_sub
-- name    : O3.euclideanBarycenter_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:27:14.810537+00:00
-- url     : https://prove2.me/theorems/e7aba197-3f47-41bb-a453-61218eb88a85
-- title:
--   O3: euclidean Barycenter sub
-- statement:
--   The actual two barycenters have the source displacement.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L161-L169
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L161-L169

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
set_option autoImplicit true
open O3

theorem O3.euclideanBarycenter_sub {d : ℕ} {A a : ℝ}
    (hAa : A + a ≠ 0) (x z zNext : Vec d) :
    euclideanBarycenter A a x zNext - euclideanBarycenter A a x z =
      (a / (A + a)) • (zNext - z) := by sorry
