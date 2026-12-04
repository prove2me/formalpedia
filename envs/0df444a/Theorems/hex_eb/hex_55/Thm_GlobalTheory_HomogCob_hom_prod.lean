-- Prove2me | Theorems.hex_eb.hex_55.Thm_GlobalTheory_HomogCob_hom_prod
-- name    : GlobalTheory.HomogCob.hom_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:20.606712+00:00
-- url     : https://prove2.me/theorems/eb55860f-e6d7-5c43-89fa-70eb4323ffd4
-- title:
--   Homog Cob: hom prod
-- statement:
--   The Homog Cob construction uses the hom prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L42-L50

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.HomogCob.hom_prod {σ τ : Type} {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, ∀ e : τ →₀ ℕ, e.degree ≠ 1 → coeff e (a s) = 0) (d : σ →₀ ℕ) :
    ∀ e : τ →₀ ℕ, e.degree ≠ d.degree → coeff e (d.prod fun s n => a s ^ n) = 0 := by sorry
