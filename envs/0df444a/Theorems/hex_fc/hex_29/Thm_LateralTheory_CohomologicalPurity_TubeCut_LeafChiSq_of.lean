-- Prove2me | Theorems.hex_fc.hex_29.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafChiSq_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafChiSq_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:45:08.488148+00:00
-- url     : https://prove2.me/theorems/fc291bd4-26fc-5680-a9f2-0c2d2127b04e
-- title:
--   Tube Cut: Leaf Chi Sq of
-- statement:
--   The Tube Cut construction uses the Leaf Chi Sq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChiSqProof.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChiSqProof.lean#L14-L22

import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Definitions.hex_c0.hex_92.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChiSqProof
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafChiSq_of : LeafChiSq := by sorry
