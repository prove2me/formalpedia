-- Prove2me | Theorems.hex_f9.hex_78.Thm_GlobalTheory_length_quot_range_eq_addVal_det
-- name    : GlobalTheory.length_quot_range_eq_addVal_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:45:43.739189+00:00
-- url     : https://prove2.me/theorems/f97800c9-02f7-4824-ac11-58a80272dc4d
-- title:
--   Global Theory: length quot range eq add Val det
-- statement:
--   The Global Theory construction uses the length quot range eq add Val det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthQuotRangeEqAddValDet.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthQuotRangeEqAddValDet.lean#L13-L22

import Mathlib
import Definitions.hex_b8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_Imports
import Definitions.hex_63.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthEqTopOfFinrankNeZero
import Definitions.hex_96.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotRangeEqAddValDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.length_quot_range_eq_addVal_det {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) :
    Module.length R (M ⧸ LinearMap.range f) = addVal R (LinearMap.det f) := by sorry
