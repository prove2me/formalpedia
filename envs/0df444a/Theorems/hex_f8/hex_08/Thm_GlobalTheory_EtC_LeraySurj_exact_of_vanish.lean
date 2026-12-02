-- Prove2me | Theorems.hex_f8.hex_08.Thm_GlobalTheory_EtC_LeraySurj_exact_of_vanish
-- name    : GlobalTheory.EtC.LeraySurj.exact_of_vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:21.685939+00:00
-- url     : https://prove2.me/theorems/f808cd96-e9fb-585e-9ddf-4f8d97460fbd
-- title:
--   Leray Surj: exact of vanish
-- statement:
--   The Leray Surj construction uses the exact of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimplicialCochainRepresentingClassAcyclicL.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimplicialCochainRepresentingClassAcyclicL.lean#L65-L71

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_56.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyPresheafClassesAsCocyclesStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_63.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimplicialCochainRepresentingClassAcyclicL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LeraySurj
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.LeraySurj.exact_of_vanish (F : Shv R) (P : PSh) (m : ℤ) (h0 : ∀ y : H R (disc.obj P) F m, y = 0)
    (t : (free R).obj P ⟶ (res R F).X m) (ht : t ≫ (res R F).d m (m + 1) = 0) :
    ∃ y : (free R).obj P ⟶ (res R F).X (m - 1), t = y ≫ (res R F).d (m - 1) m := by sorry
