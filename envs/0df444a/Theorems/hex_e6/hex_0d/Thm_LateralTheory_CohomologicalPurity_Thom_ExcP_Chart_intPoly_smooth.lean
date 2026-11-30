-- Prove2me | Theorems.hex_e6.hex_0d.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_intPoly_smooth
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.intPoly_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:18.51457+00:00
-- url     : https://prove2.me/theorems/e60df796-c13a-5959-a002-a4cc44cf0c55
-- title:
--   Chart: int Poly smooth
-- statement:
--   The Chart construction uses the int Poly smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWGmPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWGmPf.lean#L8-L12

import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_6c.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWGmPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.intPoly_smooth : (algebraMap ℤ (Polynomial ℤ)).Smooth := by sorry
