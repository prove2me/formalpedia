-- Prove2me | Theorems.hex_ef.hex_04.Thm_GlobalTheory_FlagModulus_twoSided_mulVec
-- name    : GlobalTheory.FlagModulus.twoSided_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:36:04.179978+00:00
-- url     : https://prove2.me/theorems/ef043cc3-2578-510a-ab61-6b0bf8596312
-- title:
--   Flag Modulus: two Sided mul Vec
-- statement:
--   The Flag Modulus construction uses the two Sided mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L111-L113

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}

theorem GlobalTheory.FlagModulus.twoSided_mulVec (f g X : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    twoSided f g X *ᵥ y = f *ᵥ (X *ᵥ (g *ᵥ y)) := by sorry
