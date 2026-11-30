-- Prove2me | Theorems.hex_f8.hex_a4.Thm_GlobalTheory_DetAdResultant_det_aeval_eq_resultant_of_splits
-- name    : GlobalTheory.DetAdResultant.det_aeval_eq_resultant_of_splits
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T12:43:35.093745+00:00
-- url     : https://prove2.me/theorems/f8a4a0a4-abf5-4045-b027-680b952d16ee
-- title:
--   Det Ad Resultant: det aeval eq resultant of splits
-- statement:
--   The Det Ad Resultant construction uses the det aeval eq resultant of splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCommutatorMapEqCharpolyResultant.lean#L6-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCommutatorMapEqCharpolyResultant.lean#L6-L23

import Mathlib
import Definitions.hex_c3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdEApply
import Definitions.hex_d4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCommutatorMapEqCharpolyResultant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma GlobalTheory.StableLatCount Polynomial
open GlobalTheory GlobalTheory.DetAdResultant

theorem GlobalTheory.DetAdResultant.det_aeval_eq_resultant_of_splits {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (g : K[X]) (hg : g.Monic) (hs : g.Splits) :
    (aeval A g).det = resultant A.charpoly g := by sorry
