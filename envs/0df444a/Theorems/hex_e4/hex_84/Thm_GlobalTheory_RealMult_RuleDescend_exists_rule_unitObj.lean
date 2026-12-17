-- Prove2me | Theorems.hex_e4.hex_84.Thm_GlobalTheory_RealMult_RuleDescend_exists_rule_unitObj
-- name    : GlobalTheory.RealMult.RuleDescend.exists_rule_unitObj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:15:46.006308+00:00
-- url     : https://prove2.me/theorems/e48433a2-7d76-53f7-942a-96d43d4b2be7
-- title:
--   Rule Descend: exists rule unit Obj
-- statement:
--   The Rule Descend construction uses the exists rule unit Obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleUnitObj.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleUnitObj.lean#L13-L23

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatLevelOf
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeRankTwo
import Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObj
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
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
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.RuleDescend

theorem GlobalTheory.RealMult.RuleDescend.exists_rule_unitObj :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (N : ℕ), 1 ≤ N →
  ∀ (R₀ : Type) [CommRing R₀] (k : ℕ) (r₀ : Rule (rapObj 𝔠) R₀ k) (r : Rule (levObj 𝔠 N) R₀ k),
  (∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h : levObj 𝔠 N R X)
    (hX : X.IsRapoport) (δ : X.DetGen), r.val R X h δ = r₀.val R X hX δ) →
  ∃ r' : Rule (unitObj 𝔠 N) R₀ k,
    (∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h : levObj 𝔠 N R X) (δ : X.DetGen),
      r'.val R X h.1 δ = r.val R X h δ) ∧
    ∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h : IsUnit ((N : ℕ) : R))
      (hX : X.IsRapoport) (δ : X.DetGen), r'.val R X h δ = r₀.val R X hX δ := by sorry
