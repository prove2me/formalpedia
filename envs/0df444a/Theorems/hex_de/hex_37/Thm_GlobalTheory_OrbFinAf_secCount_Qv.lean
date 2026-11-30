-- Prove2me | Theorems.hex_de.hex_37.Thm_GlobalTheory_OrbFinAf_secCount_Qv
-- name    : GlobalTheory.OrbFinAf.secCount_Qv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:16:14.796252+00:00
-- url     : https://prove2.me/theorems/de37d1f2-c741-53fb-8d29-0445770852d6
-- title:
--   Orb Fin Af: sec Count Qv
-- statement:
--   The Orb Fin Af construction uses the sec Count Qv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsLocallyCompact.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsLocallyCompact.lean#L16-L20

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_ed.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsLocallyCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.secCount_Qv {p : ℕ} [Fact p.Prime] (v : AwayP p) : SecondCountableTopology (Qv v) := by sorry
