-- Prove2me | Theorems.hex_ed.hex_b9.Thm_GlobalTheory_EtC_chains_disc_biprod_isIso
-- name    : GlobalTheory.EtC.chains_disc_biprod_isIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:55.386398+00:00
-- url     : https://prove2.me/theorems/edb9d94b-02c8-55ab-ba43-b73855752c62
-- title:
--   Et C: chains disc biprod is Iso
-- statement:
--   The Et C construction uses the chains disc biprod is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChainsDiscBiprodDescIsIso.lean#L31-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChainsDiscBiprodDescIsIso.lean#L31-L66

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChainsDiscBiprodDescIsIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory.EtC
open ChainsIso

theorem GlobalTheory.EtC.chains_disc_biprod_isIso : ∀ (R : Type) [CommRing R] {P₁ P₂ Q : PSh} (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q),
    IsIso (biprod.desc ((free R).map f₁) ((free R).map f₂)) →
      IsIso (biprod.desc ((chains R).map (disc.map f₁)) ((chains R).map (disc.map f₂))) := by sorry
