-- Prove2me | Theorems.hex_dd.hex_70.Thm_GlobalTheory_TwoLattices_dsum_conj
-- name    : GlobalTheory.TwoLattices.dsum_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:40:23.203019+00:00
-- url     : https://prove2.me/theorems/dd709951-5fa4-55fa-a1d6-e6aab37404d2
-- title:
--   Two Lattices: dsum conj
-- statement:
--   The Two Lattices construction uses the dsum conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L121-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L121-L134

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

theorem GlobalTheory.TwoLattices.dsum_conj {Γ H : Subgroup G} (hc : Cover Γ H) {Φ : G → ℂ} (hl : ∀ (γ : Γ) g, Φ ((γ : G) * g) = Φ g)
    (hr : ∀ κ ∈ H, ∀ g, Φ (g * κ) = Φ g) (δ x : G) :
    dsum (cj Γ δ) (cj H x) (fun g => Φ (δ⁻¹ * g * x)) = dsum Γ H Φ := by sorry
