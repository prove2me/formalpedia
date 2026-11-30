-- Prove2me | Theorems.hex_e2.hex_a9.Thm_GlobalTheory_OrbFinAf_isCompact_IntV
-- name    : GlobalTheory.OrbFinAf.isCompact_IntV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:04.857636+00:00
-- url     : https://prove2.me/theorems/e2a9e15d-ad9b-5eaf-9186-185881004ef0
-- title:
--   Orb Fin Af: is Compact Int V
-- statement:
--   The Orb Fin Af construction uses the is Compact Int V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactIntegralUnitaryPointsAtPlace.lean#L34-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactIntegralUnitaryPointsAtPlace.lean#L34-L79

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_46.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OrbFinAf.isCompact_IntV : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p), IsCompact (IntV G v) := by sorry
