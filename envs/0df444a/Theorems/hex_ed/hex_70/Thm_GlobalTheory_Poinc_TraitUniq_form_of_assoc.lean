-- Prove2me | Theorems.hex_ed.hex_70.Thm_GlobalTheory_Poinc_TraitUniq_form_of_assoc
-- name    : GlobalTheory.Poinc.TraitUniq.form_of_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:57:12.457705+00:00
-- url     : https://prove2.me/theorems/ed7009bb-dd8e-5cbf-9802-330fec34b549
-- title:
--   Trait Uniq: form of assoc
-- statement:
--   The Trait Uniq construction uses the form of assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitLatticesIsoFormsProportionalRamification.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitLatticesIsoFormsProportionalRamification.lean#L23-L57

import Mathlib
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationLineBundleUnifIso
import Definitions.hex_8c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnifPolarizationSquareIso
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_9f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibrePullbackSiegelTraitModelStatement
import Definitions.hex_14.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleTraitFibreEqUniversalStatement
import Definitions.hex_52.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitLatticesIsoFormsProportionalRamification
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TraitUniq

theorem GlobalTheory.Poinc.TraitUniq.form_of_assoc {V V' W : Type} [CommRing V] [IsDomain V] [CommRing V'] [IsDomain V'] [CommRing W] [IsDomain W]
    {Dg : DegPre V} {Dg' : DegPre V'} {ϖ : V} {ϖ' : V'} {β : LinearMap.BilinForm ℤ Dg.X}
    {β' : LinearMap.BilinForm ℤ Dg'.X} (hβ : ∀ a b, β a b = β b a) (hβ' : ∀ a b, β' a b = β' b a)
    (hm : IsMonomial Dg ![ϖ] ![β]) (hm' : IsMonomial Dg' ![ϖ'] ![β']) (f : V →+* W) (f' : V' →+* W)
    (ε : Dg.X ≃+ Dg'.X) {w : W} (hw : Irreducible w) {m m' : ℕ} (h : Associated (f ϖ) (w ^ m))
    (h' : Associated (f' ϖ') (w ^ m'))
    (hε : ∀ y r r', PsiCoord Dg y r → PsiCoord Dg' (ε y) r' → Associated (f r ^ 2) (f' r' ^ 2)) :
    ∀ a b, (m : ℤ) * β a b = m' * β' (ε a) (ε b) := by sorry
