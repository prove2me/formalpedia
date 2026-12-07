-- Prove2me | Theorems.hex_ea.hex_9e.Thm_GlobalTheory_PinCoord_topL_mul
-- name    : GlobalTheory.PinCoord.topL_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:26:31.831408+00:00
-- url     : https://prove2.me/theorems/ea9e295c-06fe-59e4-bf8e-7f4119adb747
-- title:
--   Pin Coord: top L mul
-- statement:
--   The Pin Coord construction uses the top L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstEqInvChar.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstEqInvChar.lean#L106-L110

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.PinCoord

theorem GlobalTheory.PinCoord.topL_mul {κ : Type} [CommRing κ] {n r : ℕ} (hrn : r ≤ n) (A : Matrix (Fin n) (Fin r) κ) (B : Matrix (Fin r) (Fin r) κ) :
    topL r (A * B) = topL r A * B := by sorry
