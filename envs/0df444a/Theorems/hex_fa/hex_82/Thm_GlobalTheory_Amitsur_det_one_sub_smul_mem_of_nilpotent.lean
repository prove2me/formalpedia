-- Prove2me | Theorems.hex_fa.hex_82.Thm_GlobalTheory_Amitsur_det_one_sub_smul_mem_of_nilpotent
-- name    : GlobalTheory.Amitsur.det_one_sub_smul_mem_of_nilpotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:23.960916+00:00
-- url     : https://prove2.me/theorems/fa825bde-e141-4f96-ae15-a94b65e3f89c
-- title:
--   Amitsur: det one sub smul mem of nilpotent
-- statement:
--   The Amitsur construction uses the det one sub smul mem of nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L11-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L11-L93

import Mathlib
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemOfCharpolyCoeffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory
open GlobalTheory.Amitsur
open Matrix Polynomial

theorem GlobalTheory.Amitsur.det_one_sub_smul_mem_of_nilpotent {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (U : Subring A) (t : A) (N : ℕ) (ht : t ^ N = 0) (S : Set (Matrix ι ι A))
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hsm : ∀ a ∈ S, t • a ∈ S)
    (hdet : ∀ a ∈ S, (1 - a).det ∈ U) :
    ∀ B ∈ AddSubmonoid.closure S, (1 - t • B).det ∈ U := by sorry
