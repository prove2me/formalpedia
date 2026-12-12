-- Prove2me | Theorems.hex_e1.hex_9f.Thm_GlobalTheory_CompanionTheory_CapScal_sum_top
-- name    : GlobalTheory.CompanionTheory.CapScal.sum_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:42:22.759653+00:00
-- url     : https://prove2.me/theorems/e19f841f-1369-5d0e-8d77-47f9902289cb
-- title:
--   Cap Scal: sum top
-- statement:
--   The Cap Scal construction uses the sum top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L84-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L84-L106

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_22.hex_17.Thm_Formalism_DivisionValues_sum_top
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial

theorem GlobalTheory.CompanionTheory.CapScal.sum_top {n : ℕ} (L : Fin n → ℝ) (S B : Finset (Fin n)) (hc : S.card = B.card)
    (hsep : ∀ b ∈ B, ∀ s ∈ S, s ∉ B → L s < L b) :
    ∑ a ∈ S, L a ≤ ∑ a ∈ B, L a ∧ (∑ a ∈ S, L a = ∑ a ∈ B, L a → S = B) := by sorry
