-- Prove2me | Theorems.hex_f2.hex_fb.Thm_GlobalTheory_FibreProj_pol_eq_multiDiff
-- name    : GlobalTheory.FibreProj.pol_eq_multiDiff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:55:48.435481+00:00
-- url     : https://prove2.me/theorems/f2fb2929-91cc-5a07-aa2f-8c7fd73ab893
-- title:
--   Fibre Proj: pol eq multi Diff
-- statement:
--   The Fibre Proj construction uses the pol eq multi Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L19-L28

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ArInt
open GlobalTheory GlobalTheory.FibreProj
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.FibreProj.pol_eq_multiDiff [DecidableEq ι] (φ : (ι → ℤ) → ℝ) :
    pol φ = multiDiff (fun i => (Pi.single i 1 : ι → ℤ)) φ 0 := by sorry
