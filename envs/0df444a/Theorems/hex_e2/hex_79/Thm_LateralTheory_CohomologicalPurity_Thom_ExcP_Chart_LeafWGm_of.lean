-- Prove2me | Theorems.hex_e2.hex_79.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafWGm_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWGm_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:17.10206+00:00
-- url     : https://prove2.me/theorems/e279a8ce-79c6-54f9-a72e-859327631832
-- title:
--   Chart: Leaf WGm of
-- statement:
--   The Chart construction uses the Leaf WGm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWGmPf.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWGmPf.lean#L40-L40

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

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWGm_of : LeafWGm := by sorry
