-- Prove2me | Theorems.hex_e6.hex_2c.Thm_GlobalTheory_InertThetaCompare_exists_partner
-- name    : GlobalTheory.InertThetaCompare.exists_partner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:36:12.280874+00:00
-- url     : https://prove2.me/theorems/e62c474a-632d-561d-bdf2-1148c200a98f
-- title:
--   Inert Theta Compare: exists partner
-- statement:
--   The Inert Theta Compare construction uses the exists partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L471-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L471-L500

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting

theorem GlobalTheory.InertThetaCompare.exists_partner {q : ℕ} (hq : q ≠ 0) (a t : ℕ) (α : Fin (a / 2) → ℂ) (hα : ∀ l, α l ≠ 0) :
    ∃ β : Fin ((a + t) / 2) → ℂ, (∀ l, β l ≠ 0) ∧ twPar (a + t) a β = twPar a (a + t) α + strPar q t := by sorry
