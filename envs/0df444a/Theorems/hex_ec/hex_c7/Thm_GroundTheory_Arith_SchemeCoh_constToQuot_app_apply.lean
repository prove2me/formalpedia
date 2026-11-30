-- Prove2me | Theorems.hex_ec.hex_c7.Thm_GroundTheory_Arith_SchemeCoh_constToQuot_app_apply
-- name    : GroundTheory.Arith.SchemeCoh.constToQuot_app_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:19.223708+00:00
-- url     : https://prove2.me/theorems/ecc790f2-33a4-5d7a-9aa6-d3fa593e7c63
-- title:
--   Scheme Coh: const To Quot app apply
-- statement:
--   The Scheme Coh construction uses the const To Quot app apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L283-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L283-L284

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)

theorem GroundTheory.Arith.SchemeCoh.constToQuot_app_apply (V : X.Opens) (t : constSections V) (z : V) :
    ((constToQuot D).hom.app (op V) t).1 z = QuotientAddGroup.mk (t.1 z) := by sorry
