-- Prove2me | Theorems.hex_f4.hex_cd.Thm_GlobalTheory_FibreInt_flatOf_single_one
-- name    : GlobalTheory.FibreInt.flatOf_single_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:28.137368+00:00
-- url     : https://prove2.me/theorems/f4cd5134-5507-54b3-9a88-bb3f68c2f266
-- title:
--   Fibre Int: flat Of single one
-- statement:
--   The Fibre Int construction uses the flat Of single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOne.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOne.lean#L14-L20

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

theorem GlobalTheory.FibreInt.flatOf_single_one {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    flatOf τ0 (Pi.single i 1) = Sum.elim (0 : Fin g → ℝ) (Pi.single i (1 : ℝ)) := by sorry
