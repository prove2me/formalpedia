-- Prove2me | Theorems.hex_de.hex_fd.Thm_LateralTheory_CohomologicalPurity_Cl_LeafGenCart_of
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafGenCart_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:30.414398+00:00
-- url     : https://prove2.me/theorems/defda4e3-d25b-59a2-b861-8ba44791c030
-- title:
--   Cl: Leaf Gen Cart of
-- statement:
--   The Cl construction uses the Leaf Gen Cart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGenPf.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGenPf.lean#L18-L30

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_e4.hex_7e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.LeafGenCart_of (hK : LeafGenKer) : LeafGenCart := by sorry
