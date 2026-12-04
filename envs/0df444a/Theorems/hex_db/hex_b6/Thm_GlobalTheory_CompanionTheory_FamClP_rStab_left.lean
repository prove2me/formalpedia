-- Prove2me | Theorems.hex_db.hex_b6.Thm_GlobalTheory_CompanionTheory_FamClP_rStab_left
-- name    : GlobalTheory.CompanionTheory.FamClP.rStab_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:08:39.826033+00:00
-- url     : https://prove2.me/theorems/dbb68b79-40f8-5fb1-92d9-9189be0b7411
-- title:
--   Fam Cl P: r Stab left
-- statement:
--   The Fam Cl P construction uses the r Stab left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFamInf.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFamInf.lean#L19-L26

import Mathlib
import Definitions.hex_88.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FinConv
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.FC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FamClP
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.FamClP.rStab_left (u : H → ℂ) (k : H) : rStab (fun z => u (k * z)) = rStab u := by sorry
