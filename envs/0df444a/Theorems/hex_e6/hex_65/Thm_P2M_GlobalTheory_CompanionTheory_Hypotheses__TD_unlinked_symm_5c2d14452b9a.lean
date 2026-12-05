-- Prove2me | Theorems.hex_e6.hex_65.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_unlinked_symm_5c2d14452b9a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_unlinked_symm_5c2d14452b9a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:52:13.865919+00:00
-- url     : https://prove2.me/theorems/e6652524-0cc2-5c59-8765-412300c810b8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD unlinked symm 5c2d14452b9a: P2 M Global Theory Companion Theory Hypotheses  TD unlinked symm 5c2d14452b9a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD unlinked symm 5c2d14452b9a construction uses the P2 M Global Theory Companion Theory Hypotheses  TD unlinked symm 5c2d14452b9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L229-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L229-L234

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_unlinked_symm_5c2d14452b9a {x y : IrrGL k} (h : ∀ j : ℤ, |j| ≤ 1 → x ≠ y.nu (j : ℂ)) (j : ℤ) (hj : |j| ≤ 1) :
    y ≠ x.nu (j : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«unlinked_symm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_unlinked_symm_5c2d14452b9a
