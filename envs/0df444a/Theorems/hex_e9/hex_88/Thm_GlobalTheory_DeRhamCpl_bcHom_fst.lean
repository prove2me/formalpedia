-- Prove2me | Theorems.hex_e9.hex_88.Thm_GlobalTheory_DeRhamCpl_bcHom_fst
-- name    : GlobalTheory.DeRhamCpl.bcHom_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:15:33.511896+00:00
-- url     : https://prove2.me/theorems/e988620a-73be-5677-b496-3dcebd4a01a0
-- title:
--   De Rham Cpl: bc Hom fst
-- statement:
--   The De Rham Cpl construction uses the bc Hom fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcObjIsAbelianScheme.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcObjIsAbelianScheme.lean#L62-L65

import Mathlib
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcObjIsAbelianScheme
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsGrpPullback isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRhamCpl
open GlobalTheory.PDiv (ModPow)
variable {O O' B B' : Type} [CommRing O] [CommRing O'] [CommRing B] [CommRing B']

theorem GlobalTheory.DeRhamCpl.bcHom_fst {σ : O →+* O'} {a : O →+* B} {a' : O' →+* B'} {τ : B →+* B'}
    (h : a'.comp σ = τ.comp a) {A : Over (Sp O)} {A' : Over (Sp O')} {φ : A'.left ⟶ A.left}
    (hφ : φ ≫ A.hom = A'.hom ≫ spMap σ) :
    bcHom h hφ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ := by sorry
