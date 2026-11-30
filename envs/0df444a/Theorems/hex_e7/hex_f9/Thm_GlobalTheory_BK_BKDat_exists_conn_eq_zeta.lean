-- Prove2me | Theorems.hex_e7.hex_f9.Thm_GlobalTheory_BK_BKDat_exists_conn_eq_zeta
-- name    : GlobalTheory.BK.BKDat.exists_conn_eq_zeta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:23:47.581906+00:00
-- url     : https://prove2.me/theorems/e7f91db3-08fe-58e7-ba9c-c1ea75fd8e20
-- title:
--   BKDat: exists conn eq zeta
-- statement:
--   The BKDat construction uses the exists conn eq zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyMemRangeOfInvariantVector.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyMemRangeOfInvariantVector.lean#L121-L132

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyMemRangeOfInvariantVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
noncomputable section
open GlobalTheory GlobalTheory.BK
open GlobalTheory.BK.BKDat
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Algebra O K] [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}

theorem GlobalTheory.BK.BKDat.exists_conn_eq_zeta (D : BKDat O K l e a ι η H) {y : Vec K a ι} (hy : y ∈ D.Yl) :
    ∃ s ∈ D.MMl, s ∈ D.desc.inv ∧ D.conn s = D.zeta y := by sorry
