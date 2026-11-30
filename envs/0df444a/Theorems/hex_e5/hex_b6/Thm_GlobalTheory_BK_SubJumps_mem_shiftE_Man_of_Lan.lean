-- Prove2me | Theorems.hex_e5.hex_b6.Thm_GlobalTheory_BK_SubJumps_mem_shiftE_Man_of_Lan
-- name    : GlobalTheory.BK.SubJumps.mem_shiftE_Man_of_Lan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:40:59.199891+00:00
-- url     : https://prove2.me/theorems/e5b697c3-8482-53e1-8e0d-cc20d4d59af3
-- title:
--   Sub Jumps: mem shift E Man of Lan
-- statement:
--   The Sub Jumps construction uses the mem shift E Man of Lan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinJumpsSubsetOfSplitMono.lean#L203-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinJumpsSubsetOfSplitMono.lean#L203-L208

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}

theorem GlobalTheory.BK.SubJumps.mem_shiftE_Man_of_Lan (D : BKDat O K l e a ι η H) {j k : ℤ} (h : k + η ≤ j) {z : Vec K a ι}
    (hz : z ∈ shiftE l e j (D.ext (Rpi O K l e))) : z ∈ shiftE l e k (D.Mext (Rpi O K l e)) := by sorry
