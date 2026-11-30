-- Prove2me | Theorems.hex_df.hex_01.Thm_GlobalTheory_CompanionTheory_LevBd_lE_cE
-- name    : GlobalTheory.CompanionTheory.LevBd.lE_cE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:54:57.489877+00:00
-- url     : https://prove2.me/theorems/df01d236-74dc-5cff-9080-bf7898e480e3
-- title:
--   Lev Bd: l E c E
-- statement:
--   The Lev Bd construction uses the l E c E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L288-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L288-L293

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

theorem GlobalTheory.CompanionTheory.LevBd.lE_cE (E1 E2 : Fin n → Fin n → Module.End ℂ V) (lev : Fin n → ℕ) (r : Bool) (p q : Fin n) (s : Bool)
    (a b : Fin n) : lE E1 E2 r p q * cE lev s a b = cE lev s a b * lE E1 E2 r p q := by sorry
