-- Prove2me | Theorems.hex_fd.hex_0c.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeTwoRes_of_deRhamCochain
-- name    : GlobalTheory.PDForm.LiftRes.smoothLift_degreeTwoRes_of_deRhamCochain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:59:11.305922+00:00
-- url     : https://prove2.me/theorems/fd0cc66a-2aa1-522d-b6b6-3c4b4d8f8370
-- title:
--   Lift Res: smooth Lift degree Two Res of de Rham Cochain
-- statement:
--   The Lift Res construction uses the smooth Lift degree Two Res of de Rham Cochain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L149-L152

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)

theorem GlobalTheory.PDForm.LiftRes.smoothLift_degreeTwoRes_of_deRhamCochain (w : Tot2 (OAff D.s)) :
    Λ.Res2 ((fun U V W a b ↦ Λ.e W (w.1 U V W a b), fun U V a ↦ f1 Λ V (w.2.1 U V a),
      fun U ↦ fm Λ U 2 (w.2.2 U)) : (KL Λ).T2) w := by sorry
