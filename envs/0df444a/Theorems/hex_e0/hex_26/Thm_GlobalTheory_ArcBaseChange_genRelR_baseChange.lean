-- Prove2me | Theorems.hex_e0.hex_26.Thm_GlobalTheory_ArcBaseChange_genRelR_baseChange
-- name    : GlobalTheory.ArcBaseChange.genRelR_baseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:57:34.720058+00:00
-- url     : https://prove2.me/theorems/e02666c4-128e-526c-829f-a0daa7dbb648
-- title:
--   Arc Base Change: gen Rel R base Change
-- statement:
--   The Arc Base Change construction uses the gen Rel R base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorsThetaSectionArcWitnessBaseChange.lean#L43-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorsThetaSectionArcWitnessBaseChange.lean#L43-L75

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcBaseChange
variable {B B' B₀ B₀' : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {M₀' : LB B₀'}
  {φ : B ⟶ B₀} {φ' : B' ⟶ B₀'} {Φ : B' ⟶ B} {π : B₀' ⟶ B₀}
variable {w : LB.Iso M (M₀.pull φ)} {wD : LB.Iso M' (M.pull Φ)} {wp : LB.Iso M₀' (M₀.pull π)}
  {w' : LB.Iso M' (M₀'.pull φ')}

theorem GlobalTheory.ArcBaseChange.genRelR_baseChange (hs : φ' ≫ π = Φ ≫ φ) (S : Sq w wD wp w') (hw : w.IsGen) (hM : M.IsLB) (hM₀ : M₀.IsLB)
    {K : Type} [Fintype K] {ε : K → ℤ} {T T' N N' : Scheme.{0}} {o : K → (T ⟶ B)} {o' : K → (T' ⟶ B')}
    {g : K → (N ⟶ B₀)} {g' : K → (N' ⟶ B₀')} {t : LB.Gen (LB.LinComb M o ε)} {t' : LB.Gen (LB.LinComb M' o' ε)}
    {ν : LB.Gen (LB.LinComb M₀ g ε)} {ν' : LB.Gen (LB.LinComb M₀' g' ε)} (ht : t.IsGen) (hν : ν.IsGen)
    {h : T' ⟶ T} {d : N' ⟶ N} (ho : ∀ k, o' k ≫ Φ = h ≫ o k)
    (Ht : PMaps wD o' o ε t' t h) (Hν : PMaps wp g' g ε ν' ν d)
    {A A' : Type} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] {q : Sp A' ⟶ Sp A}
    {v : Sp A ⟶ T} {v' : Sp A' ⟶ T'} {κ : Sp A ⟶ N} {κ' : Sp A' ⟶ N'} (hv : v' ≫ h = q ≫ v) (hκ : κ' ≫ d = q ≫ κ)
    (hp : ∀ k, (v' ≫ o' k) ≫ φ' = κ' ≫ g' k)
    (H : GenRelR w (LB.pullGen _ _ _ t v) (LB.pullGen _ _ _ ν κ)) :
    GenRelR w' (LB.pullGen _ _ _ t' v') (LB.pullGen _ _ _ ν' κ') := by sorry
