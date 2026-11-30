-- Prove2me | Theorems.hex_e2.hex_13.Thm_GlobalTheory_NilLift_form_star
-- name    : GlobalTheory.NilLift.form_star
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:06:16.905988+00:00
-- url     : https://prove2.me/theorems/e213f11e-5537-4df3-862b-e999d883772b
-- title:
--   Nil Lift: form star
-- statement:
--   The Nil Lift construction uses the form star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalIntegralLiftOfOrthogon.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalIntegralLiftOfOrthogon.lean#L72-L77

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalIntegralLiftOfOrthogon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLift
variable {E : Type} [Field E] [StarRing E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
local notation "𝒽" => Formalism.UG.hform (starRingEnd E) J

theorem GlobalTheory.NilLift.form_star (hJ : Formalism.UG.IsHerm (starRingEnd E) J) (x y : Fin n → E) :
    star (𝒽 x y) = 𝒽 y x := by sorry
