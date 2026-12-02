-- Prove2me | Theorems.hex_f9.hex_cb.Thm_GlobalTheory_UPel_HT_Gen_GDatum_isSimpleRing
-- name    : GlobalTheory.UPel.HT.Gen.GDatum.isSimpleRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:46.295155+00:00
-- url     : https://prove2.me/theorems/f9cbd67f-73a7-5ed2-8d82-48db0c3cf788
-- title:
--   GDatum: is Simple Ring
-- statement:
--   The GDatum construction uses the is Simple Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfCentralIdem.lean#L204-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfCentralIdem.lean#L204-L213

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedTensorIntNumberField
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open NumberField
open scoped TensorProduct

theorem GlobalTheory.UPel.HT.Gen.GDatum.isSimpleRing (G : GDatum) : IsSimpleRing (ℚ ⊗[ℤ] G.O) := by sorry
