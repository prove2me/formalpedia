-- Prove2me | Theorems.hex_de.hex_a2.Thm_GlobalTheory_EtC_LerayOne_cech_cocycle_of_pull_eq_zero
-- name    : GlobalTheory.EtC.LerayOne.cech_cocycle_of_pull_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:37:26.782195+00:00
-- url     : https://prove2.me/theorems/dea2a8e6-670f-5256-af42-68bfbb24bfdf
-- title:
--   Leray One: cech cocycle of pull eq zero
-- statement:
--   The Leray One construction uses the cech cocycle of pull eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyOneCechCocycleOfPullbackZero.lean#L43-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyOneCechCocycleOfPullbackZero.lean#L43-L138

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LerayOne

theorem GlobalTheory.EtC.LerayOne.cech_cocycle_of_pull_eq_zero : ∀ (R : Type) [CommRing R] (F : Shv R) (Y X : Scheme.{0}) (f : Y ⟶ X) (x : H R (sch.obj X) F 1), pull R (sch.map f) F 1 x = 0 → ∃ s : (free R).obj ((cech f).obj (op ⦋1⦌)) ⟶ F, cobd s = 0 ∧ IsCls s (pull R (cechAug f) F 1 x) := by sorry
