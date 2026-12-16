-- Prove2me | Theorems.hex_ea.hex_a6.Thm_GlobalTheory_Mum_Recog_rec_trait
-- name    : GlobalTheory.Mum.Recog.rec_trait
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:25:29.843124+00:00
-- url     : https://prove2.me/theorems/eaa6b36c-e459-52b2-997b-40a67fa30d4a
-- title:
--   Recog: rec trait
-- statement:
--   The Recog construction uses the rec trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTowerRecognition.lean#L213-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTowerRecognition.lean#L213-L268

import Mathlib
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIsIffPull
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerRecognition
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Recog
open GlobalTheory.Ex GlobalTheory.TorusExt GlobalTheory.SeriesCompare GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
attribute [local instance] gtGroup

theorem GlobalTheory.Mum.Recog.rec_trait {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : GlobalTheory.LN.CDvr V)
    {D D' : DegData V (maximalIdeal V)} {A : PolAV (Sp (FractionRing V))}
    {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [Algebra (FractionRing V) C] (hC : CExt V (maximalIdeal V) C) {N N' : NumD C} (ν : NumOf D.toPre C N)
    (ν' : NumOf D'.toPre C N') {f : ∀ k, QkPt D.toPre C k → (TFK (R := V) C ⟶ A.A)}
    {f' : ∀ k, QkPt D'.toPre C k → (TFK (R := V) C ⟶ A.A)} (G : GoodLab D.toPre A C f) (G' : GoodLab D'.toPre A C f')
    {n : ℕ} (hn : n.Prime) (ho : Odd n) (hu : IsUnit (n : V)) (hd : ∀ g : N.Gt, ∃ g', g' ^ n = g)
    (gal : ∀ (σ : C ≃ₐ[FractionRing V] C) (p pσ : QkPt D.toPre C ((n ^ 1) ^ 2)) (p' pσ' : QkPt D'.toPre C ((n ^ 1) ^ 2)),
      QkExt (σ : C →+* C) p pσ → QkExt (σ : C →+* C) p' pσ' → f _ p = f' _ p' → f _ pσ = f' _ pσ')
    (hc : ∀ j, ∃ c : Cˣ, ∀ p p' q q', ν.QPt p q → ν'.QPt p' q' → f ((n ^ j) ^ 2) p = f' _ p' →
      N'.tx (n ^ j) q' = c * N.tx (n ^ j) q)
    (h0 : ∃ q : N.QT ((n ^ 1) ^ 2), N.tx (n ^ 1) q ≠ 0) :
    ∃ e : IsPullDeg (RingHom.id V) D.toPre D'.toPre, ∀ j (p : QkPt D.toPre C (n ^ j)) (p' : QkPt D'.toPre C (n ^ j)),
      p'.y = e.xe.symm p.y → IsPullGtF (RingHom.id V) e C p.g p'.g → f _ p = f' _ p' := by sorry
