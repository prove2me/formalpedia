-- Prove2me | Theorems.hex_f6.hex_d3.Thm_GlobalTheory_FibreInt_riem_flatOf_single
-- name    : GlobalTheory.FibreInt.riem_flatOf_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:27.20155+00:00
-- url     : https://prove2.me/theorems/f6d3e5d0-7bc6-5d04-b55b-7b757cb34fc9
-- title:
--   Fibre Int: riem flat Of single
-- statement:
--   The Fibre Int construction uses the riem flat Of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOne.lean#L32-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOne.lean#L32-L53

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreInt

theorem GlobalTheory.FibreInt.riem_flatOf_single {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (hs : τ0.IsSymm) (i j : Fin g) :
    riem (flatOf τ0 (Pi.single i 1)) (flatOf τ0 (Pi.single j 1)) = 0 ∧
    riem (flatOf τ0 (Pi.single i Complex.I)) (flatOf τ0 (Pi.single j Complex.I)) = 0 ∧
    riem (flatOf τ0 (Pi.single i 1)) (flatOf τ0 (Pi.single j Complex.I)) =
      (τ0.map Complex.im)⁻¹ j i := by sorry
