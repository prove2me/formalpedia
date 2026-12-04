-- Prove2me | Theorems.hex_f4.hex_f5.Thm_GlobalTheory_ThetaCharts_exists_charts
-- name    : GlobalTheory.ThetaCharts.exists_charts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:12:29.640267+00:00
-- url     : https://prove2.me/theorems/f4f5d0d2-5ead-5e7e-ac9c-d18ee9f9b9b1
-- title:
--   Theta Charts: exists charts
-- statement:
--   The Theta Charts construction uses the exists charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCharts.lean#L224-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCharts.lean#L224-L326

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTateIsoZetaEq
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCharts
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaCharts
open GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {S : Scheme.{0}}
variable {l : Geo.Tor.Level H} {B : Type} [CommRing B] {b : Base l B} {s₀ : S ⟶ Sp B}

theorem GlobalTheory.ThetaCharts.exists_charts (hL : Laws) (hL2 : Laws2) (o₀ : Obj D l b s₀) {F L : Type} [Field F] [CharZero F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (s : S ⟶ Sp F) [QuasiCompact s] [LocallyOfFiniteType s] {m : ℕ} (hm : Odd m)
    {ξ : Lˣ} (hξ : IsPrimitiveRoot ξ (m ^ 2)) :
    ∃ (Ix : Type) (_ : Finite Ix) (A : Ix → Type) (_ : ∀ i, CommRing (A i)) (x : ∀ i, Sp (A i) ⟶ S) (gam : ∀ i, L →+* A i)
      (J : Type) (_ : Finite J) (q : D.La → J) (w : ∀ i, J → A i), Function.Surjective q ∧
      (∀ i, ((gam i).comp (algebraMap F L)).FiniteType) ∧ (∀ i, x i ≫ s = spMap ((gam i).comp (algebraMap F L))) ∧
      (∀ (K : Type) [Field K] (y : Sp K ⟶ S) (o : Full D K) (φ : o.P.A.left ⟶ o₀.t.G.left) (β : L →+* K),
        IsFibre o₀.t y o φ → y ≫ s = spMap (β.comp (algebraMap F L)) → (o.I.ζ (m ^ 2) : K) = β ξ →
        ∃ (i : Ix) (f : A i →+* K), f.comp (gam i) = β ∧ o.Theta m fun a => f (w i (q a))) ∧
      ∀ (i : Ix) (K : Type) [Field K] (f : A i →+* K) (o : Full D K) (φ : o.P.A.left ⟶ o₀.t.G.left),
        IsFibre o₀.t (spMap f ≫ x i) o φ → ∃ I', (I'.ζ (m ^ 2) : K) = f (gam i ξ) ∧
          Full.Theta { o with I := I' } m fun a => f (w i (q a)) := by sorry
