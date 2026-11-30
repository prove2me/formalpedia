-- Prove2me | Theorems.hex_f5.hex_85.Thm_GlobalTheory_FockIrr_act_diag_of_mem_wtSub
-- name    : GlobalTheory.FockIrr.act_diag_of_mem_wtSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:29:13.320226+00:00
-- url     : https://prove2.me/theorems/f585d4cd-1bf2-5b8e-a2f3-9c084a10c4e0
-- title:
--   Fock Irr: act diag of mem wt Sub
-- statement:
--   The Fock Irr construction uses the act diag of mem wt Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IrreducibleOfWeightLine.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IrreducibleOfWeightLine.lean#L12-L17

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_8b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemISupInfWeightSubmoduleOfDiagonalStableStatement
import Definitions.hex_9c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleOfWeightLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
open GlobalTheory GlobalTheory.FockIrr

theorem GlobalTheory.FockIrr.act_diag_of_mem_wtSub {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {act : Mat p q →ₗ[ℂ] Module.End ℂ V} {μ : Ix p q → ℚ} {v : V} (h : v ∈ wtSub act μ)
    (a : Ix p q) : act (Eab a a) v = ((μ a : ℚ) : ℂ) • v := by sorry
