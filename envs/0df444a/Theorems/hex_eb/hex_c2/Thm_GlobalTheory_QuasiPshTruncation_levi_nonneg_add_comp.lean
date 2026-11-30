-- Prove2me | Theorems.hex_eb.hex_c2.Thm_GlobalTheory_QuasiPshTruncation_levi_nonneg_add_comp
-- name    : GlobalTheory.QuasiPshTruncation.levi_nonneg_add_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:51.996409+00:00
-- url     : https://prove2.me/theorems/ebc21800-3c2f-44f6-86f9-406a7820fb94
-- title:
--   Quasi Psh Truncation: levi nonneg add comp
-- statement:
--   The Quasi Psh Truncation construction uses the levi nonneg add comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L48-L60

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem GlobalTheory.QuasiPshTruncation.levi_nonneg_add_comp {φ F : (ι → ℂ) → ℝ} {G : ℝ → ℝ} {z w : ι → ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hF : ContDiffAt ℝ 2 F z) (hG : ContDiff ℝ 2 G)
    (hG1 : 0 ≤ deriv G (F z)) (hG1' : deriv G (F z) ≤ 1) (hG2 : 0 ≤ deriv (deriv G) (F z))
    (h0 : 0 ≤ levi φ z w) (h1 : 0 ≤ levi (fun y => φ y + F y) z w) :
    0 ≤ levi (fun y => φ y + G (F y)) z w := by sorry
