-- Prove2me | Theorems.hex_e0.hex_ca.Thm_GlobalTheory_T_crystallineDeRhamRelation_natural_smoothLift_morphism
-- name    : GlobalTheory.T.crystallineDeRhamRelation_natural_smoothLift_morphism
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:51:48.203484+00:00
-- url     : https://prove2.me/theorems/e0ca2f5d-03ac-5053-b9d2-2f46208a7089
-- title:
--   T: crystalline De Rham Relation natural smooth Lift morphism
-- statement:
--   The T construction uses the crystalline De Rham Relation natural smooth Lift morphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineDeRhamRelationNaturalSmoothLiftMorphiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineDeRhamRelationNaturalSmoothLiftMorphiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamRelationNaturalSmoothLiftMorphism
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_c0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamRelationNaturalSmoothLiftMorphiStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.crystallineDeRhamRelation_natural_smoothLift_morphism : (∀ (D D' : Data) (Λ : Lift D) (Λ' : Lift D') (σ : D.R →+* D'.R) (φ : D'.X ⟶ D.X) (φ₀ : D'.X₀ ⟶ D.X₀) (hφ : φ ≫ D.s = D'.s ≫ spMap σ) (m : IsMor D.κ D.t D'.κ D'.t σ φ₀), φ₀ ≫ D.i = D'.i ≫ φ → ∀ c h h', Λ.Rel1 c h → Λ'.Rel1 (m.pull1 c) h' → IsPull1 hφ h h') ∧ ∀ (D D' : Data) (Λ : Lift D) (Λ' : Lift D') (σ : D.R →+* D'.R) (φ : D'.X ⟶ D.X) (φ₀ : D'.X₀ ⟶ D.X₀) (hφ : φ ≫ D.s = D'.s ≫ spMap σ) (m : IsMor D.κ D.t D'.κ D'.t σ φ₀), φ₀ ≫ D.i = D'.i ≫ φ → ∀ c h h', Λ.Rel2 c h → Λ'.Rel2 (m.pull2 c) h' → IsPull2 hφ h h' := by sorry
