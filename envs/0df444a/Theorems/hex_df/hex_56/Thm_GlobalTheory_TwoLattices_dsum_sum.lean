-- Prove2me | Theorems.hex_df.hex_56.Thm_GlobalTheory_TwoLattices_dsum_sum
-- name    : GlobalTheory.TwoLattices.dsum_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:39:54.951279+00:00
-- url     : https://prove2.me/theorems/df561944-79f8-55c4-81e8-c1a639586d72
-- title:
--   Two Lattices: dsum sum
-- statement:
--   The Two Lattices construction uses the dsum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L84-L90

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]

theorem GlobalTheory.TwoLattices.dsum_sum (Γ H : Subgroup G) {ι : Type} (s : Finset ι) (Φ : ι → G → ℂ) :
    dsum Γ H (fun g => ∑ i ∈ s, Φ i g) = ∑ i ∈ s, dsum Γ H (Φ i) := by sorry
