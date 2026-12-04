-- Prove2me | Theorems.hex_f2.hex_09.Thm_GlobalTheory_PadicUnfold_Period_chArg_smul_extZero
-- name    : GlobalTheory.PadicUnfold.Period.chArg_smul_extZero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:16.890352+00:00
-- url     : https://prove2.me/theorems/f2091884-12ed-5109-926d-81794f929c0f
-- title:
--   Period: ch Arg smul ext Zero
-- statement:
--   The Period construction uses the ch Arg smul ext Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumModGPeriodValues.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumModGPeriodValues.lean#L35-L39

import Mathlib
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingAffineLinearMapAddEqAddFrM
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period
open Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.UnfoldedLatticeData

theorem GlobalTheory.PadicUnfold.Period.chArg_smul_extZero {k : Type} [CommRing k] {n' n c : ℕ} (a : k)
    (y : (Fin n' → k) →ₗ[k] (Fin n → k)) : Loc.chArg (a • extZero (c + 1) c y) = 0 := by sorry
