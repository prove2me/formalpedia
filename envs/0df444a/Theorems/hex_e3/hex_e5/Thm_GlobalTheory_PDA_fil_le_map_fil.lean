-- Prove2me | Theorems.hex_e3.hex_e5.Thm_GlobalTheory_PDA_fil_le_map_fil
-- name    : GlobalTheory.PDA.fil_le_map_fil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:10:26.083068+00:00
-- url     : https://prove2.me/theorems/e3e50135-3345-5e4b-8ec9-39d7766564de
-- title:
--   PDA: fil le map fil
-- statement:
--   The PDA construction uses the fil le map fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltrationIdealLeMapOfIsDPMorphism.lean#L10-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltrationIdealLeMapOfIsDPMorphism.lean#L10-L62

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltrationIdealLeMapOfIsDPMorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDA

theorem GlobalTheory.PDA.fil_le_map_fil : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (C : Type) [CommRing C]
    (J' : Ideal C) (δ' : DividedPowers J') (f : B →+* C), IsDPMorphism δ δ' f → J' = J.map f →
    ∀ N, fil δ' N ≤ (fil δ N).map f := by sorry
