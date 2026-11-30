-- Prove2me | Theorems.hex_db.hex_ae.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_exists_sum_of_add_bar_eq_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.exists_sum_of_add_bar_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:10.631396+00:00
-- url     : https://prove2.me/theorems/dbaebf9b-98b2-5731-8579-89e995bb594d
-- title:
--   Trace Form Dual System: exists sum of add bar eq one
-- statement:
--   The Trace Form Dual System construction uses the exists sum of add bar eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L231-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L231-L279

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
variable {E Y}
variable (E Y)
variable {E Y}
variable (E Y)
variable {E Y}
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.exists_sum_of_add_bar_eq_one (w : 𝓞 E) (hw : w + bar E w = 1) (l : Exponent E Y) :
    ∃ (n : ℕ) (u v : Fin n × Fin n → Y),
      (∀ y y', l.form y y' =
        ∑ p, (y (u p) * bar E (y' (v p)) + y (v p) * bar E (y' (u p)))) ∧
      ∀ β : balancedForms E Y,
        pairing l β = ∑ p, (quad β (u p + v p) - quad β (u p) - quad β (v p)) := by sorry
