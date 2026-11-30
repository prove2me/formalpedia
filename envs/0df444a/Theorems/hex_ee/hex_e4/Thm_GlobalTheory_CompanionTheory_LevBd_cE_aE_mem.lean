-- Prove2me | Theorems.hex_ee.hex_e4.Thm_GlobalTheory_CompanionTheory_LevBd_cE_aE_mem
-- name    : GlobalTheory.CompanionTheory.LevBd.cE_aE_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:55.191346+00:00
-- url     : https://prove2.me/theorems/eee4e52d-ac0f-5363-80fd-40f5c866e348
-- title:
--   Lev Bd: c E a E mem
-- statement:
--   The Lev Bd construction uses the c E a E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L492-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L492-L500

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevBd.cE_aE_mem {lev : Fin n → ℕ} {j : ℕ} {y : Cq n V} (hy : y ∈ chU lev j) (u : Bool) (a c : Fin n) (t : Bool)
    (b d : Fin n) : cE lev u a c (aE lev t b d y) ∈ chU lev j := by sorry
