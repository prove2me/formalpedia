-- Prove2me | Theorems.hex_e9.hex_14.Thm_LateralTheory_E_Deg0Pf_Deg0_of
-- name    : LateralTheory.E.Deg0Pf.Deg0_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:02:59.282941+00:00
-- url     : https://prove2.me/theorems/e9146fe2-5b68-5161-a012-8c7b5a113a6f
-- title:
--   Deg0 Pf: Deg0 of
-- statement:
--   The Deg0 Pf construction uses the Deg0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L31-L37

import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
import Definitions.hex_82.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_PrimMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.AcycQAPf
open LateralTheory LateralTheory.E LateralTheory.E.Deg0Pf

theorem LateralTheory.E.Deg0Pf.Deg0_of : LateralTheory.E.AcycQAPf.Deg0 := by sorry
