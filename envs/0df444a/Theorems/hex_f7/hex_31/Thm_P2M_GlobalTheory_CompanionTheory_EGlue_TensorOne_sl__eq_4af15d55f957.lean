-- Prove2me | Theorems.hex_f7.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_sl__eq_4af15d55f957
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_sl__eq_4af15d55f957
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:48:44.525258+00:00
-- url     : https://prove2.me/theorems/f7312f87-75dd-542a-bb04-3c0ec02685ea
-- title:
--   P2 M Global Theory Companion Theory EGlue Tensor One sl  eq 4af15d55f957: P2 M Global Theory Companion Theory EGlue Tensor One sl  eq 4af15d55f957
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Tensor One sl  eq 4af15d55f957 construction uses the P2 M Global Theory Companion Theory EGlue Tensor One sl  eq 4af15d55f957 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L61-L65

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.TensorOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_sl__eq_4af15d55f957 {F : H E a b → ℂ} {m₂ : GA E b} {φ : Sm E a} (h : φ.1 = fun x => F (x, m₂)) : sl₁ F m₂ = φ := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«TensorOne».«sl₁_eq» := P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_sl__eq_4af15d55f957
