-- Prove2me | Theorems.hex_f9.hex_69.Thm_GlobalTheory_ArcCompare_typings_agree
-- name    : GlobalTheory.ArcCompare.typings_agree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:38.585239+00:00
-- url     : https://prove2.me/theorems/f96938e6-b4af-520b-bd0d-67983b7423f0
-- title:
--   Arc Compare: typings agree
-- statement:
--   The Arc Compare construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsUniqueH0Section.lean#L351-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsUniqueH0Section.lean#L351-L395

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_cf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIffStatement
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullbackStatement
import Definitions.hex_cd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMapStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPointStatement
import Definitions.hex_ba.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamilyStatement
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints hiding Wit WitBC
open GlobalTheory.ConstTan GlobalTheory.FormalPoint ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.ArcCompare.typings_agree :
    (∀ (A : Type) [CommRing A] [IsDomain A] (D₀ : Out.DegPre A),
      (∀ ν : Out.GtPt D₀ (epsR A), GtTanR ν ↔ IsTanGt ν) ∧
      (∀ (m : ℕ) (cf : Fin m → A) (e : Fin m → Out.GtPt D₀ (epsR A)) ν, GtComb cf e ν ↔ IsCombGt e cf ν) ∧
      (∀ (r : A) (th th' : D₀.P.L.Sec), ThMul r th th' ↔ IsMulSec r th th') ∧
      (∀ th : D₀.P.L.Sec, ThNZ th ↔ FibrewiseNe th) ∧
      ∀ (A' : Type) [CommRing A'] [IsDomain A'] (D₁ : Out.DegPre A') (f : A →+* A') (p : Out.IsPullDeg f D₀ D₁),
        (∀ ν ν₁, LetBC p ν ν₁ ↔ LetterBC p ν ν₁) ∧ ∀ th th₁, ThBC p th th₁ ↔ SecBC p th th₁) ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l)
      (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A]
      (b : O →+* A) (a : ArcIn Dw l β A b),
      (∀ (A' : Type) [CommRing A'] [IsDomain A'] (b' : O →+* A') (a' : ArcIn Dw l β A' b') (f : A →+* A')
        (p : Out.IsPullDeg f a.D₀ a'.D₀),
        (InBC f a a' p → InputBC f a a' p) ∧ (InputBC f a a' p ↔ ∃ s sA h, InBC f a (relevel a' s sA h) p) ∧
        ∀ (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ),
          (∀ (χ' : Sp (PowerSeries A') ⟶ Y.X) (W' : Wit Y a' χ'), GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.WitBC f p W W' →
            χ' = spMap (PowerSeries.map f) ≫ χ) ∧
          ∀ W' : Wit Y a' (spMap (PowerSeries.map f) ≫ χ),
            GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.WitBC f p W W' ↔ InputBC f a a' p ∧ WitBC f p W W') ∧
      ∀ (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ),
        (∀ th θ, ThetaOf W th θ ↔ ∃ σ θ', ThetaId W th σ ∧ SectionOfLineBundleOne σ θ' ∧ HEq θ θ') ∧
        (∀ th σ, ThetaId W th σ ↔ ∃ θ θ', ThetaOf W th θ ∧ SectionOfLineBundleOne σ θ' ∧ HEq θ θ') ∧
        ∀ [IsLocalRing A],
          (∀ ν v, LieId W ν v ↔ GtTanR ν ∧ LieImg W ν v) ∧
          (∀ [IsNoetherianRing A] (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)),
            (∀ ρ, ArcBasis W ρ e ↔ ∀ τ, (letI := H.starRing; IsEigBasisGt a.oa (ρ τ) (e τ))) ∧
            ∀ io : c.F →+* FractionRing A, IsLetters a io e ↔
              io.comp β = (algebraMap A (FractionRing A)).comp b ∧ ∃ ρ : (E →+* ℂ) → (𝓞 E →+* A),
                (∀ τ, (algebraMap A (FractionRing A)).comp (ρ τ) = io.comp (embK c τ)) ∧ ArcBasis W ρ e) ∧
          ∀ (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)) (th : a.D₀.P.L.Sec) (S : Type) [CommRing S]
            [Algebra c.F S] (io : PowerSeries A →+* S) (y : FrPt Xo c S),
            (IsArcFrPt W e th io y → (∀ τ k, GtTanR (e τ k)) ∧ IsArcFr W e th io y) ∧
            ((∀ z : Sp S ⟶ Xo.XF c, z ≫ Y.j = spMap io ≫ χ → z ≫ pullback.fst _ _ = y.x →
                z ≫ pullback.snd _ _ = spMap (algebraMap c.F S)) →
              (∀ τ k, GtTanR (e τ k)) → IsArcFr W e th io y → IsArcFrPt W e th io y) ∧
            (Mono (spMap β) → (IsArcFrPt W e th io y ↔ (∀ τ k, GtTanR (e τ k)) ∧
              spMap io ≫ χ ≫ Y.s = spMap (algebraMap c.F S) ≫ spMap β ∧ IsArcFr W e th io y)) := by sorry
