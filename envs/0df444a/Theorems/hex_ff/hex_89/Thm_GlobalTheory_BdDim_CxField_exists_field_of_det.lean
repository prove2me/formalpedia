-- Prove2me | Theorems.hex_ff.hex_89.Thm_GlobalTheory_BdDim_CxField_exists_field_of_det
-- name    : GlobalTheory.BdDim.CxField.exists_field_of_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:54:59.532774+00:00
-- url     : https://prove2.me/theorems/ff89d371-a22a-5e87-8437-55a86554e7ca
-- title:
--   Cx Field: exists field of det
-- statement:
--   The Cx Field construction uses the exists field of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizedFibresOfSignature.lean#L138-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizedFibresOfSignature.lean#L138-L180

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_63.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalTriplePullback
import Definitions.hex_e8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsObjOfUniformisedTripleComplex
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_94.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizedFibresOfSignature
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing MonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.BdDim GlobalTheory.BdDim.CxField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.BdDim.CxField.exists_field_of_det (l₀ : Level H) (T : PAT H (Sp ℂ)) {p q : ℕ}
    (hdet : ∀ τ : 𝓞 E →+* ℂ, (τ H.rt = H.rt0 → LieMult T.t.act (𝟙 (Sp ℂ)) τ p) ∧
      (τ H.rt ≠ H.rt0 → LieMult T.t.act (𝟙 (Sp ℂ)) τ q)) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (ι : K →+* ℂ) (P₀ : Out.PolAV (Sp K))
      (φ₀ : T.pol.A.left ⟶ P₀.A.left), TrLe K (Module.finrank ℚ E / 2 * p * q) ∧ IsPolFibre ι P₀ T.pol φ₀ := by sorry
