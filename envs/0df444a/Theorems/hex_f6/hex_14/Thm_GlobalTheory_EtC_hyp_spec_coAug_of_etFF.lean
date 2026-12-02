-- Prove2me | Theorems.hex_f6.hex_14.Thm_GlobalTheory_EtC_hyp_spec_coAug_of_etFF
-- name    : GlobalTheory.EtC.hyp_spec_coAug_of_etFF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:45:50.059152+00:00
-- url     : https://prove2.me/theorems/f61434cf-ef05-5f8a-9771-f7d91e850846
-- title:
--   Et C: hyp spec co Aug of et FF
-- statement:
--   The Et C construction uses the hyp spec co Aug of et FF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveResolutionOfEtaleFaithfullyFlat.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveResolutionOfEtaleFaithfullyFlat.lean#L17-L22

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicProperties
import Definitions.hex_df.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChange
import Definitions.hex_98.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveChainsQuasiIsoOfLocallySurjectiveStatement
import Definitions.hex_a2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveResolutionOfEtaleFaithfullyFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.hyp_spec_coAug_of_etFF : ∀ (R : Type) [CommRing R] (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → Hyp R (Scheme.Spec.rightOp ⋙ sch.op) (coAug g) := by sorry
