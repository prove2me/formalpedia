-- Prove2me | Theorems.hex_e8.hex_6c.Thm_GlobalTheory_LBObs_Model_exists_isObU
-- name    : GlobalTheory.LBObs.Model.exists_isObU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:36:07.966948+00:00
-- url     : https://prove2.me/theorems/e86c6d96-eb30-5406-a979-a803733664e5
-- title:
--   Model: exists is Ob U
-- statement:
--   The Model construction uses the exists is Ob U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsObUNeZero.lean#L140-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsObUNeZero.lean#L140-L185

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R₀}
variable (hI : I ^ 2 = 0)
include hI

theorem GlobalTheory.LBObs.Model.exists_isObU (hs : Function.Surjective π) (L : Pre I π F) (hL : L.IsFun) (α : Aug I π R₁)
    {u : ∀ (T T' : C) (_ : T ⟶ T'), (F.obj T')ˣ} (hu : UCoc F u) : ∃ c, IsObU L α u c := by sorry
