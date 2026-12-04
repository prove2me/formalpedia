-- Prove2me | Theorems.hex_e7.hex_e9.Thm_GlobalTheory_CompanionTheory_RmCharacter_alt_den
-- name    : GlobalTheory.CompanionTheory.RmCharacter.alt_den
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:13.727153+00:00
-- url     : https://prove2.me/theorems/e7e9d7ee-3390-5995-a3e8-2a26fbab349d
-- title:
--   Rm Character: alt den
-- statement:
--   The Rm Character construction uses the alt den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylCharEqGtChar.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylCharEqGtChar.lean#L40-L49

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_c6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualWeylModuleInvRationalPointEqConjCharAt
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmCharacter
open ReciprocityTheory.ChartRestriction.TR.Weyl PositivityTheory.RgBcC

theorem GlobalTheory.CompanionTheory.RmCharacter.alt_den {n : ℕ} (t : Fin n → ℂ) :
    alt n ((0 : Fin n → ℤ) + delta n) t = (Matrix.of fun i j : Fin n => t i ^ (n - 1 - (j : ℕ))).det := by sorry
