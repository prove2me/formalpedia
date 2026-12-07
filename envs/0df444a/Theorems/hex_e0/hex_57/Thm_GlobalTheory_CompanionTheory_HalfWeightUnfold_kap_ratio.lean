-- Prove2me | Theorems.hex_e0.hex_57.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_kap_ratio
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.kap_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:49.250043+00:00
-- url     : https://prove2.me/theorems/e057e4c9-f6c2-5534-8b4c-f3a26ede14a6
-- title:
--   Half Weight Unfold: kap ratio
-- statement:
--   The Half Weight Unfold construction uses the kap ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L133-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L133-L158

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightUnfold

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.kap_ratio (k ν : ℕ) (s U w : ℂ) (hU : 0 < U.im) (hw : 0 < w.im) :
    (U / w) ^ k * conj ((-I * U) ^ (1 / 2 : ℂ) * (-I * w) ^ (-(1 / 2 : ℂ)) * (U / w) ^ ν) *
        ((normSq (U / w) : ℝ) : ℂ) ^ (-(om k ν s)) =
      KK (al k ν s) (be k ν s) U.im U.re * (KK (al k ν s) (be k ν s) w.im w.re)⁻¹ := by sorry
