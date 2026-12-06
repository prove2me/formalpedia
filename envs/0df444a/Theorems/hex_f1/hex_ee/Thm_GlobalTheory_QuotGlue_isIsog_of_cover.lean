-- Prove2me | Theorems.hex_f1.hex_ee.Thm_GlobalTheory_QuotGlue_isIsog_of_cover
-- name    : GlobalTheory.QuotGlue.isIsog_of_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:06:54.389608+00:00
-- url     : https://prove2.me/theorems/f1ee7ec3-df65-5e41-9dd1-3e4fc358b815
-- title:
--   Quot Glue: is Isog of cover
-- statement:
--   The Quot Glue construction uses the is Isog of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L164-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L164-L221

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientOfOpenCoverReducedBase
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.QuotGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem GlobalTheory.QuotGlue.isIsog_of_cover {I : Type} {p : ℕ} {S : Scheme.{0}} [IsReduced S] {s : S ⟶ Sp (KA l)} {V : I → Scheme.{0}}
    {s' : ∀ i, V i ⟶ Sp (KA l)} {f : ∀ i, V i ⟶ S} [∀ i, IsOpenImmersion (f i)] (hc : ∀ x, ∃ i y, f i y = x)
    {o₁ o₂ : Ob D l s} {o₁' o₂' : ∀ i, Ob D l (s' i)} (n₁ : ∀ i, ObjMap (o₁' i) o₁ (f i))
    (n₂ : ∀ i, ObjMap (o₂' i) o₂ (f i)) (ψ : o₁.t.G ⟶ o₂.t.G) (ψ' : ∀ i, (o₁' i).t.G ⟶ (o₂' i).t.G)
    (hψ : ∀ i, (ψ' i).left ≫ (n₂ i).cm.F = (n₁ i).cm.F ≫ ψ.left) (hI : ∀ i, IsIsog (o₁' i) (o₂' i) p (ψ' i)) :
    IsIsog o₁ o₂ p ψ := by sorry
