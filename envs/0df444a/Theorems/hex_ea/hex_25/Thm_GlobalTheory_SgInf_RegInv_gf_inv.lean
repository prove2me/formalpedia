-- Prove2me | Theorems.hex_ea.hex_25.Thm_GlobalTheory_SgInf_RegInv_gf_inv
-- name    : GlobalTheory.SgInf.RegInv.gf_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:34.625586+00:00
-- url     : https://prove2.me/theorems/ea25f62a-1940-542e-883d-fbab3ec28725
-- title:
--   Reg Inv: gf inv
-- statement:
--   The Reg Inv construction uses the gf inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselZhatInvAndRegularIff.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselZhatInvAndRegularIff.lean#L50-L53

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_61.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselZhatInvAndRegularIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.RegInv

theorem GlobalTheory.SgInf.RegInv.gf_inv {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) {γ : Mat k r} (h : γ ∈ GG k r) :
    Gf k r z' z γ⁻¹ = Gf k r z z' γ := by sorry
