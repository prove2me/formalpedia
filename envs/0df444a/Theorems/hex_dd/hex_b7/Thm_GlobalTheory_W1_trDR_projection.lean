-- Prove2me | Theorems.hex_dd.hex_b7.Thm_GlobalTheory_W1_trDR_projection
-- name    : GlobalTheory.W1.trDR_projection
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:04:03.725665+00:00
-- url     : https://prove2.me/theorems/ddb7eb71-a569-4d64-9be8-27b7648f8303
-- title:
--   W1: tr DR projection
-- statement:
--   The W1 construction uses the tr DR projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamFormTraceProjectionFormula.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamFormTraceProjectionFormula.lean#L14-L26

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_16.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChangeStatement
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceExistsUniqueStatement
import Definitions.hex_d5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceProjectionFormula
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
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.W1

theorem GlobalTheory.W1.trDR_projection : ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L], ∀ (α : DR k K) (β : DR k L),
    trDR k K L (mapDR k K L α * β) = α * trDR k K L β ∧ trDR k K L (β * mapDR k K L α) = trDR k K L β * α := by sorry
