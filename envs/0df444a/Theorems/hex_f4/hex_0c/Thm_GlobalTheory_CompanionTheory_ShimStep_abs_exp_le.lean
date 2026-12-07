-- Prove2me | Theorems.hex_f4.hex_0c.Thm_GlobalTheory_CompanionTheory_ShimStep_abs_exp_le
-- name    : GlobalTheory.CompanionTheory.ShimStep.abs_exp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:53.688476+00:00
-- url     : https://prove2.me/theorems/f40cafef-20fc-5803-975c-8699d1e0ce0e
-- title:
--   Shim Step: abs exp le
-- statement:
--   The Shim Step construction uses the abs exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L27-L30

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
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
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep

theorem GlobalTheory.CompanionTheory.ShimStep.abs_exp_le (C u : ℝ) (hu : 0 ≤ u) :
    C * Real.exp (C * u) ≤ |C| * Real.exp (|C| * u) := by sorry
