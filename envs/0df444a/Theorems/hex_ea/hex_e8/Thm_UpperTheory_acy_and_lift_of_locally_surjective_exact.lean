-- Prove2me | Theorems.hex_ea.hex_e8.Thm_UpperTheory_acy_and_lift_of_locally_surjective_exact
-- name    : UpperTheory.acy_and_lift_of_locally_surjective_exact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:24.892528+00:00
-- url     : https://prove2.me/theorems/eae81294-3e62-5078-b097-ca673e992ecb
-- title:
--   Upper Theory: acy and lift of locally surjective exact
-- statement:
--   The Upper Theory construction uses the acy and lift of locally surjective exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyAndLiftOfLocallySurjectiveExact.lean#L36-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyAndLiftOfLocallySurjectiveExact.lean#L36-L82

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_d6.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonHypercohomologyFreeOfSuppOfSectionsV
import Definitions.hex_e7.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyMiddleOfShortExact
import Definitions.hex_a3.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyRightOfShortExact
import Definitions.hex_50.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftFreeToMiddleOfShortExactAcy
import Definitions.hex_36.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftFreeToKernelOfShortExactVanishingSecti
import Definitions.hex_f6.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyAndLiftOfLocallySurjectiveExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.acy_and_lift_of_locally_surjective_exact :
    ∀ (Q : Scheme.{0} → Prop), (∀ {V U : Scheme.{0}}, (V ⟶ U) → Q U → Q V) → ∀ (A C₁ Z : Shv ℤ) (i : A ⟶ C₁) (d : C₁ ⟶ Z) (w : i ≫ d = 0), Mono i → (ShortComplex.mk i d w).Exact → (∀ U : Scheme.{0}, Q U → ∀ b : Sec Z U, Loc U fun V g => ∃ a : Sec C₁ V, Sec.map d a = Sec.res g b) → Acy Q A → Acy Q C₁ → Acy Q Z ∧ ∀ P : PSh, Supp Q P → ∀ f : (free ℤ).obj P ⟶ Z, ∃ h : (free ℤ).obj P ⟶ C₁, h ≫ d = f := by sorry
