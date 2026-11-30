-- Prove2me | Theorems.hex_ee.hex_07.Thm_GlobalTheory_CompanionTheory_LevChainRel_unit_comm
-- name    : GlobalTheory.CompanionTheory.LevChainRel.unit_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:11.738278+00:00
-- url     : https://prove2.me/theorems/ee07f97c-330c-58e7-8469-3c8ea66653f2
-- title:
--   Lev Chain Rel: unit comm
-- statement:
--   The Lev Chain Rel construction uses the unit comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L26-L42

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.unit_comm (k l k' l' : Lt n) :
    ((creL k * annL l) * (creL k' * annL l') - (creL k' * annL l') * (creL k * annL l) : Module.End ℂ (Cq n V)) =
      (if l = k' then creL k * annL l' else 0) - (if l' = k then creL k' * annL l else 0) := by sorry
