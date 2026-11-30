-- Prove2me | Theorems.hex_f1.hex_c5.Thm_GlobalTheory_EtC_ExtOnto_unit_surjective
-- name    : GlobalTheory.EtC.ExtOnto.unit_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:38:08.445904+00:00
-- url     : https://prove2.me/theorems/f1c59d70-32e8-495d-abbe-938fb296cbd1
-- title:
--   Ext Onto: unit surjective
-- statement:
--   The Ext Onto construction uses the unit surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodSectionLocallyTmul.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodSectionLocallyTmul.lean#L10-L23

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_c6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafExtendScalarsZmodSectionLocallyTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped ChangeOfRings
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ExtOnto

theorem GlobalTheory.EtC.ExtOnto.unit_surjective {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    (N : ModuleCat.{1} R) (z : (ModuleCat.extendScalars.{1,1,1} f).obj N) :
    ∃ m : N, ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} f).unit.app N).hom m = z := by sorry
