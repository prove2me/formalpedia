-- Prove2me | Theorems.hex_f1.hex_91.Thm_GlobalTheory_MirAvg_tr_mirEl_conj
-- name    : GlobalTheory.MirAvg.tr_mirEl_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:34:43.290668+00:00
-- url     : https://prove2.me/theorems/f191c5d6-aaa1-50f2-ba6e-01ce0ae4ab34
-- title:
--   Mir Avg: tr mir El conj
-- statement:
--   The Mir Avg construction uses the tr mir El conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetCharacterAverageVectorIndep.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetCharacterAverageVectorIndep.lean#L82-L94

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_d6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetCharacterAverageVectorIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MirAvg
open Matrix
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.MirAvg.tr_mirEl_conj {r : ℕ} (ψ : Gn g r → ℂ) (hψ : IsClass ψ) (θ : (ZMod g)ˣ →* ℂˣ)
    (a a' : Fin r → ZMod g) (b : Bool) (y : Gn g r) (H : ∀ z, mirSet a b (y * z * y⁻¹) ↔ mirSet a' b z) :
    tr (mirEl θ a b) ψ = tr (mirEl θ a' b) ψ := by sorry
