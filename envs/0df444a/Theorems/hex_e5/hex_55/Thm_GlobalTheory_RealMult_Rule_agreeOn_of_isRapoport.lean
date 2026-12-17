-- Prove2me | Theorems.hex_e5.hex_55.Thm_GlobalTheory_RealMult_Rule_agreeOn_of_isRapoport
-- name    : GlobalTheory.RealMult.Rule.agreeOn_of_isRapoport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:52:44.775164+00:00
-- url     : https://prove2.me/theorems/e55530ef-1711-5bbd-ac9c-af6a11c33ec0
-- title:
--   Rule: agree On of is Rapoport
-- statement:
--   The Rule construction uses the agree On of is Rapoport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEqOnRapoportUnitSix.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEqOnRapoportUnitSix.lean#L35-L39

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_c5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreeOn
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularRuleExtOfLevelTwelveStatement
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGeneratorStatement
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenLocalFactorizationStatement
import Definitions.hex_5c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorRuleBaseChangeStatement
import Definitions.hex_38.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatNormalFibersOpenExtensionStatement
import Definitions.hex_d3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfEqOnRapoportUnitSix
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}

theorem GlobalTheory.RealMult.Rule.agreeOn_of_isRapoport {R₀ : Type} [CommRing R₀] {k : ℕ} (s t : Rule (unitObj 𝔠 6) R₀ k)
    (hst : ∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h : IsUnit ((6 : ℕ) : R)), X.IsRapoport →
      ∀ δ : X.DetGen, s.val R X h δ = t.val R X h δ)
    {A : Type} [CommRing A] (Y : Obj F 𝔠 (Sp A)) (hY : Y.IsRapoport) : s.AgreeOn t Y := by sorry
