-- Prove2me | Theorems.hex_e7.hex_bb.Thm_LateralTheory_CohomologicalPurity_LeafFreeCok_of_inj
-- name    : LateralTheory.CohomologicalPurity.LeafFreeCok_of_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:03.5526+00:00
-- url     : https://prove2.me/theorems/e7bb479a-3495-5771-96a4-24e7546f2efa
-- title:
--   Cohomological Purity: Leaf Free Cok of inj
-- statement:
--   The Cohomological Purity construction uses the Leaf Free Cok of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L106-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L106-L106

import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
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
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.LeafFreeCok_of_inj (hI : LeafFreeCokInj) : LeafFreeCok := by sorry
