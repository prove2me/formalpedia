-- Prove2me | Theorems.hex_e2.hex_ec.Thm_GlobalTheory_Katz_Chart_ev_X
-- name    : GlobalTheory.Katz.Chart.ev_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:22:52.509312+00:00
-- url     : https://prove2.me/theorems/e2ec9316-8196-5879-a8d8-4b4121f1902f
-- title:
--   Chart: ev X
-- statement:
--   The Chart construction uses the ev X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMapOfAddFormalGroupLawEvalPoints.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMapOfAddFormalGroupLawEvalPoints.lean#L15-L20

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_bc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupHomCoordinatesExistsUniqueStatement
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentEvalCommutesSubstAndAlgebraMapStatement
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfAddFormalGroupLawEvalPoints
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_50.hex_87.Thm_GlobalTheory_FormPoly_ev_X
import Theorems.hex_ed.hex_1a.Thm_GlobalTheory_FormalLog_ev_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.Chart.ev_X {p : ℕ} {k : Type} [CommRing k] {d : ℕ} {G : PDivGroup p k} (c : Chart G d)
    (n : ℕ) (i : Fin d) : c.ev n (X i) = c.x n i := by sorry
