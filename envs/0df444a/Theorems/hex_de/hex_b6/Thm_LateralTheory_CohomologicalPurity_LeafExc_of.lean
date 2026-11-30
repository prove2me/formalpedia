-- Prove2me | Theorems.hex_de.hex_b6.Thm_LateralTheory_CohomologicalPurity_LeafExc_of
-- name    : LateralTheory.CohomologicalPurity.LeafExc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:52.161645+00:00
-- url     : https://prove2.me/theorems/deb6b6e3-3f0f-5d77-ae72-de0de0d8eead
-- title:
--   Cohomological Purity: Leaf Exc of
-- statement:
--   The Cohomological Purity construction uses the Leaf Exc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPf.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPf.lean#L29-L32

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.LeafExc_of (hF : LeafExcFormal) (hS : LeafExcSheaf) : LeafExc := by sorry
