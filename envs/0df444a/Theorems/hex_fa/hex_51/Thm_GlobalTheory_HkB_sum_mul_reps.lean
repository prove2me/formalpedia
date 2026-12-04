-- Prove2me | Theorems.hex_fa.hex_51.Thm_GlobalTheory_HkB_sum_mul_reps
-- name    : GlobalTheory.HkB.sum_mul_reps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:08:24.619148+00:00
-- url     : https://prove2.me/theorems/fa51b34d-e00a-5cc4-9f79-21a7071c1af4
-- title:
--   Hk B: sum mul reps
-- statement:
--   The Hk B construction uses the sum mul reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L47-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L47-L84

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HkB
open Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.HkB.sum_mul_reps (ρ : Γ →* Module.End ℂ W) {J L : Subgroup G} {χ : J →* ℂˣ}
    (hχ : ∀ k : J, (k : G) ∈ L → χ k = 1) {x : G} {A B : Finset G} (hA : IsDC J x A) (hB : IsDC J x B)
    (hAL : ∀ a ∈ A, a ∈ L) (hBL : ∀ b ∈ B, b ∈ L) {F : G → W} (hF : F ∈ AdForms ι ρ J χ)
    {k : G} (hkJ : k ∈ J) (hkL : k ∈ L) (h : G) :
    ∑ a ∈ A, F (h * k * a) = ∑ b ∈ B, F (h * b) := by sorry
