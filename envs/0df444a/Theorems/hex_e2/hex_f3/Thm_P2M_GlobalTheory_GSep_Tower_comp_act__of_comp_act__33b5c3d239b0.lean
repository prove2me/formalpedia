-- Prove2me | Theorems.hex_e2.hex_f3.Thm_P2M_GlobalTheory_GSep_Tower_comp_act__of_comp_act__33b5c3d239b0
-- name    : P2M_GlobalTheory_GSep_Tower_comp_act__of_comp_act__33b5c3d239b0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:35:37.355367+00:00
-- url     : https://prove2.me/theorems/e2f3927e-0a21-551e-8db7-dcb70c2920b3
-- title:
--   P2 M Global Theory GSep Tower comp act  of comp act  33b5c3d239b0: P2 M Global Theory GSep Tower comp act  of comp act  33b5c3d239b0
-- statement:
--   The P2 M Global Theory GSep Tower comp act  of comp act  33b5c3d239b0 construction uses the P2 M Global Theory GSep Tower comp act  of comp act  33b5c3d239b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTowerBaseChangeThetaMember.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTowerBaseChangeThetaMember.lean#L32-L38

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackPasteFactorisationStatement
import Definitions.hex_8d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoPullbackCommSquareStatement
import Definitions.hex_67.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationBaseChangeFiniteInjectiveStatement
import Definitions.hex_bc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValExtensionPointEqImageOfValStatement
import Definitions.hex_79.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRingRegularAtExtensionPointStatement
import Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTowerThetaMemberTermsBaseChangeStatement
import Definitions.hex_69.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValGaloisConjugateExtensionEqStatement
import Definitions.hex_e4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTowerBaseChangeThetaMember
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.GSep

theorem P2M_GlobalTheory_GSep_Tower_comp_act__of_comp_act__33b5c3d239b0 : ∀ {I : Type} {X₁ : GSet} {act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)} (𝔗 : Tower X₁ act) {K : Type} [Field K] (A' : Over (Sp K)) (y₂ : 𝔗.X₂.S.R →+* K) (φ₂ : A'.left ⟶ 𝔗.X₂.ρ.P.A.left), φ₂ ≫ 𝔗.X₂.ρ.P.A.hom = A'.hom ≫ spMap y₂ → ∀ (e : A' ⟶ A') (a : I), e.left ≫ φ₂ ≫ 𝔗.φ = φ₂ ≫ 𝔗.φ ≫ (act a).left → e.left ≫ φ₂ = φ₂ ≫ (𝔗.act₂ a).left := by sorry

alias «GlobalTheory».«GSep».«Tower».«comp_act₂_of_comp_act'» := P2M_GlobalTheory_GSep_Tower_comp_act__of_comp_act__33b5c3d239b0
