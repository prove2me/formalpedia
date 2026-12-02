-- Prove2me | Theorems.hex_ef.hex_d1.Thm_GlobalTheory_EtC_Descent_main
-- name    : GlobalTheory.EtC.Descent.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:57.411667+00:00
-- url     : https://prove2.me/theorems/efd14be6-d0d2-57ae-b6da-7a0fddb6a73d
-- title:
--   Descent: main
-- statement:
--   The Descent construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceDescentLocalEquivalence.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceDescentLocalEquivalence.lean#L12-L38

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_22.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescentStatement
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFunctorDegreeTermAugmentedExactResolutionStatement
import Definitions.hex_71.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassPropertiesStatement
import Definitions.hex_88.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCohomologyEquivalenceIffElementwiseStatement
import Definitions.hex_e6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceDescentLocalEquivalence
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main
import Theorems.hex_28.hex_48.Thm_GlobalTheory_EtC_HCEqv_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Descent

theorem GlobalTheory.EtC.Descent.main : ∀ (R : Type) [CommRing R] (F : Shv R) (T : Type 1) [Category.{0} T] (Cov : MorphismProperty T) [Cov.IsStableUnderComposition] (Φ Φ' : T ⥤ Spcᵒᵖ) (α : Φ' ⟶ Φ), Refines Cov (fun U X a => Hyp R Φ a ∧ Hyp R Φ' a) → (∀ (U : T) (n : ℤ) (x : H R (Φ.obj U).unop F n), ∃ (V : T) (g : U ⟶ V), Cov g ∧ ∃ y : H R (Φ'.obj V).unop F n, pull R (α.app V).unop F n y = pull R (Φ.map g).unop F n x) → (∀ (U : T) (n : ℤ) (y : H R (Φ'.obj U).unop F n), pull R (α.app U).unop F n y = 0 → ∃ (V : T) (g : U ⟶ V), Cov g ∧ pull R (Φ'.map g).unop F n y = 0) → ∀ U, Eqv R (α.app U).unop F := by sorry
