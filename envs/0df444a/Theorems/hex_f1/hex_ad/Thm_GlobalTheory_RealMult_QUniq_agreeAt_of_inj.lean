-- Prove2me | Theorems.hex_f1.hex_ad.Thm_GlobalTheory_RealMult_QUniq_agreeAt_of_inj
-- name    : GlobalTheory.RealMult.QUniq.agreeAt_of_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:12:52.649346+00:00
-- url     : https://prove2.me/theorems/f1ad13f5-4fa6-5454-9735-ee07b2c7e9dc
-- title:
--   QUniq: agree At of inj
-- statement:
--   The QUniq construction uses the agree At of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RuleEqOfAgreeRapoportOfLevel.lean#L114-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RuleEqOfAgreeRapoportOfLevel.lean#L114-L128

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorEqZeroOfRestrictAffineInf
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_43.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOfCoefficientSpecStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorLocallyExistsStatement
import Definitions.hex_b9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpecRestrictionCompatibleStatement
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoportOfLevel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.QUniq
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R₀ : Type} [CommRing R₀] {k : ℕ}

theorem GlobalTheory.RealMult.QUniq.agreeAt_of_inj (r s : Rule (trivialObjectCondition 𝔠) R₀ k) {R : Type} [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R))
    {J : Type} (R' : J → Type) [∀ i, CommRing (R' i)] [∀ i, Algebra R₀ (R' i)] (σ : ∀ i, R →ₐ[R₀] R' i)
    (hinj : ∀ x y : R, (∀ i, σ i x = σ i y) → x = y)
    (h : ∀ i (X' : Obj F 𝔠 (Sp (R' i))) (φ : X'.A.left ⟶ X.A.left),
      X'.IsPullBy X (spMap (σ i : R →+* R' i)) φ → r.AgreeAt s X') : r.AgreeAt s X := by sorry
