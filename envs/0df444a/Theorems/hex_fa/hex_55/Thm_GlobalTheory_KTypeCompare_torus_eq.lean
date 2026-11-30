-- Prove2me | Theorems.hex_fa.hex_55.Thm_GlobalTheory_KTypeCompare_torus_eq
-- name    : GlobalTheory.KTypeCompare.torus_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:58:03.728361+00:00
-- url     : https://prove2.me/theorems/fa55d4ef-66ac-4411-93b2-f516a7e70d87
-- title:
--   KType Compare: torus eq
-- statement:
--   The KType Compare construction uses the torus eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsWtOnIffOfTorus.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsWtOnIffOfTorus.lean#L67-L72

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_85.hex_24.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarishChandraParameters
import Definitions.hex_d6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsWtOnIffOfTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.KTypeCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {n : ℕ}

theorem GlobalTheory.KTypeCompare.torus_eq (θ : Fin n → ℝ) :
    (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) = HarishChandraRootData.torus θ := by sorry
