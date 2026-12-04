-- Prove2me | Theorems.hex_e4.hex_b2.Thm_GlobalTheory_InertiaMove_norm_pow_sub_le
-- name    : GlobalTheory.InertiaMove.norm_pow_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:46:02.216482+00:00
-- url     : https://prove2.me/theorems/e4b21ebd-0e41-52c5-bfee-1745ee314e6b
-- title:
--   Inertia Move: norm pow sub le
-- statement:
--   The Inertia Move construction uses the norm pow sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPowPrimePowSubLe.lean#L30-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPowPrimePowSubLe.lean#L30-L92

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_87.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGeomSumGaloisLe
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowIndexLeOfFixed
import Definitions.hex_8b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLt
import Definitions.hex_6b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.InertiaMove

theorem GlobalTheory.InertiaMove.norm_pow_sub_le : ∀ (l : ℕ) [Fact l.Prime] (γ : GQ l), γ ∈ (MaximalUnramifiedExtension l).fixingSubgroup → ∀ (H : Subgroup (GQ l)), H.Normal → H.index ≠ 0 → ∀ m n : ℕ, H.index ≤ l ^ m → γ ^ l ^ n ∈ H → ∀ j ≤ m, ∀ x : Om l, (∀ g ∈ H, g x = x) → ‖(γ ^ l ^ j) x - x‖ ≤ ‖((l : ℕ) : Om l)‖ ^ ((1 : ℝ) / (l : ℝ) ^ (m - j)) * ‖x‖ := by sorry
