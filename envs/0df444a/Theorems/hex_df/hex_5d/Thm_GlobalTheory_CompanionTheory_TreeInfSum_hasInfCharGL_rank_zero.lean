-- Prove2me | Theorems.hex_df.hex_5d.Thm_GlobalTheory_CompanionTheory_TreeInfSum_hasInfCharGL_rank_zero
-- name    : GlobalTheory.CompanionTheory.TreeInfSum.hasInfCharGL_rank_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:29.212782+00:00
-- url     : https://prove2.me/theorems/df5d3785-cff8-5d99-bc93-833cfbb22a04
-- title:
--   Tree Inf Sum: has Inf Char GL rank zero
-- statement:
--   The Tree Inf Sum construction uses the has Inf Char GL rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasInfCharGLRankZero.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasInfCharGLRankZero.lean#L40-L42

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_74.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasInfCharGLRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TreeInfSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.TreeInfSum.hasInfCharGL_rank_zero (V : Submodule ℂ (Sm E 0)) (τ : E →+* ℂ) : HasInfCharGL V τ 0 := by sorry
