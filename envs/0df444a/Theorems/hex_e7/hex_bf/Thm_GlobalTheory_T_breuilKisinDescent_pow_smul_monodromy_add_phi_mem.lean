-- Prove2me | Theorems.hex_e7.hex_bf.Thm_GlobalTheory_T_breuilKisinDescent_pow_smul_monodromy_add_phi_mem
-- name    : GlobalTheory.T.breuilKisinDescent_pow_smul_monodromy_add_phi_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:13.120259+00:00
-- url     : https://prove2.me/theorems/e7bff1e3-3f16-55b6-bf00-2d7094f7a309
-- title:
--   T: breuil Kisin Descent pow smul monodromy add phi mem
-- statement:
--   The T construction uses the breuil Kisin Descent pow smul monodromy add phi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentPowSmulMonodromyAddPhiMemStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentPowSmulMonodromyAddPhiMemStatement.lean#L6-L7

import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentPowSmulMonodromyAddPhiMem
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_0e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentPowSmulMonodromyAddPhiMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.breuilKisinDescent_pow_smul_monodromy_add_phi_mem : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), 1 ≤ η → η < H → 14 * H < l → 10 * H + 2 ≤ l → ∀ r : ℕ, 1 ≤ r → (∀ τ, ∀ c ∈ D.desc.chars τ, frobPeriod l c ≤ r) → (r + 2) * η < l + 1 → l ≠ 2 → ∀ y ∈ D.Y', ∀ m ∈ D.Minv, (l : K) ^ (η * (r + 1)) • D.Mon (y + D.phi m) ∈ D.Z := by sorry
