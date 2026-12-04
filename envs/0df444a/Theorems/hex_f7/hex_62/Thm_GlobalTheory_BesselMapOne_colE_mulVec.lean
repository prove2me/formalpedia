-- Prove2me | Theorems.hex_f7.hex_62.Thm_GlobalTheory_BesselMapOne_colE_mulVec
-- name    : GlobalTheory.BesselMapOne.colE_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:28.401185+00:00
-- url     : https://prove2.me/theorems/f762000f-726e-5b89-af35-9f5cc644226d
-- title:
--   Bessel Map One: col E mul Vec
-- statement:
--   The Bessel Map One construction uses the col E mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L201-L206

import Mathlib
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_a6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContDiffOnIffLocalExtension
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.BesselMapOne
open PI.UpqRep PI.HwUniqW GlobalTheory.RealBessel
variable {k r : ℕ}

theorem GlobalTheory.BesselMapOne.colE_mulVec (x : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    (((colE k r)ᴴ * Hpk k r) *ᵥ x) a = x (esI k r a) := by sorry
