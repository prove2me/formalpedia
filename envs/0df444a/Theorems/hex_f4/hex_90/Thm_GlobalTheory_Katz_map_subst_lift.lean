-- Prove2me | Theorems.hex_f4.hex_90.Thm_GlobalTheory_Katz_map_subst_lift
-- name    : GlobalTheory.Katz.map_subst_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:32.580691+00:00
-- url     : https://prove2.me/theorems/f49078b8-b8e6-56d0-8169-ec29c2aa3381
-- title:
--   Katz: map subst lift
-- statement:
--   The Katz construction uses the map subst lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L40-L45

import Mathlib
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPull
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' k'' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]
  [Field k''] [CharP k'' p]

theorem GlobalTheory.Katz.map_subst_lift {d e : ℕ} (τ : k' →+* k'') (ψ : Fin d → MvPowerSeries (Fin e) k')
    (hψ : ∀ j, constantCoeff (ψ j) = 0) (g : MvPowerSeries (Fin d) (Fr p k')) :
    MvPowerSeries.map (frMap p τ) (subst (fun j => lift p (ψ j)) g) =
      subst (fun j => lift p (MvPowerSeries.map τ (ψ j))) (MvPowerSeries.map (frMap p τ) g) := by sorry
