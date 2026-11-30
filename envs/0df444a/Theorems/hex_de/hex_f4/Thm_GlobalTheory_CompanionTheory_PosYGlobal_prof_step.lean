-- Prove2me | Theorems.hex_de.hex_f4.Thm_GlobalTheory_CompanionTheory_PosYGlobal_prof_step
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.prof_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:33.788134+00:00
-- url     : https://prove2.me/theorems/def43235-9795-5c72-85f8-968068f0ff34
-- title:
--   Pos YGlobal: prof step
-- statement:
--   The Pos YGlobal construction uses the prof step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L273-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L273-L281

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.PosYGlobal.prof_step {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {j s : ℕ} (h : j < s) (hs : s ≤ n) :
    prof n τ j + 2 * τ ≤ prof n τ s := by sorry
