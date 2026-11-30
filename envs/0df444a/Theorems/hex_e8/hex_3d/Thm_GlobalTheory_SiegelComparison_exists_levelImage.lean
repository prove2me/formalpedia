-- Prove2me | Theorems.hex_e8.hex_3d.Thm_GlobalTheory_SiegelComparison_exists_levelImage
-- name    : GlobalTheory.SiegelComparison.exists_levelImage
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:09.612674+00:00
-- url     : https://prove2.me/theorems/e83d5a9b-057e-543b-b0db-3d54bb4613b6
-- title:
--   Siegel Comparison: exists level Image
-- statement:
--   The Siegel Comparison construction uses the exists level Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CmModelsSiegelFamilyComparison.lean#L127-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CmModelsSiegelFamilyComparison.lean#L127-L235

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodPullback
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfSemilocalDedekindOfBirational
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MonoOfUnramifiedOfPoints
import Definitions.hex_03.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsClosedImmersionRestrict
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteLiftRestrict
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelDataPullbackOfLevelMap
import Definitions.hex_e6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelsSiegelFamilyComparison
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.SiegelComparison
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.SiegelComparison.exists_levelImage (L₁ : Out.Laws) (L₂ : Out.Laws2) (L₃ : Out.Laws3) [Module.Free ℤ D.La] [Module.Finite ℤ D.La]
    (Y : Model Xo c β) (hβ : IsDedFrac β) (U : Y.X.Opens) (hU : (U : Set Y.X) = abLocus Y.t.G)
    (hn : IsUnit ((l.M * l.A : ℕ) : O)) {T : Scheme.{0}} (sT : T ⟶ Sp O) [LocallyOfFiniteType sT] [QuasiCompact sT]
    (tT : SAB H T) (hT : IsProper tT.G.hom) (f : U.toScheme ⟶ T) [IsFinite f] (hf : f ≫ sT = U.ι ≫ Y.s)
    (tU : SAB H U.toScheme) (m₁ : SABMap tU Y.t U.ι) (m₂ : SABMap tU tT f) :
    ∃ (XX : Scheme.{0}) (u : U.toScheme ⟶ XX) (i : XX ⟶ T) (W : XX.Opens) (t : SAB H XX) (m : SABMap tU t u)
      (η' ηA' : D.La → (𝟙_ (Over XX) ⟶ t.G)),
      u ≫ i = f ∧ IsFinite u ∧ Surjective u ∧ Dense (W : Set XX) ∧ IsIso (u ∣_ W) ∧
      Dense ((u ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme) ∧
      IsAbelianScheme t.G ∧ IsReduced XX ∧ Flat (i ≫ sT) ∧ IsFinite i ∧ FormallyUnramified i ∧
      ∀ (a : D.La) (j' : Xo.XF c ⟶ U.toScheme) (g₁ : Xo.XF c ⟶ tU.G.left), j' ≫ U.ι = Y.j →
        (g₁ ≫ m₁.φ = (Y.oF.eta a).left ≫ Y.m.φ → g₁ ≫ m.φ = j' ≫ u ≫ (η' a).left) ∧
        (g₁ ≫ m₁.φ = (Y.oF.etaA a).left ≫ Y.m.φ → g₁ ≫ m.φ = j' ≫ u ≫ (ηA' a).left) := by sorry
