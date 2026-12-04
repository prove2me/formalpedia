-- Prove2me | Theorems.hex_fb.hex_bc.Thm_GlobalTheory_RigPullExp_gen_eq
-- name    : GlobalTheory.RigPullExp.gen_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:19:31.351651+00:00
-- url     : https://prove2.me/theorems/fbbca31b-946c-5fee-ad58-4be681a39970
-- title:
--   Rig Pull Exp: gen eq
-- statement:
--   The Rig Pull Exp construction uses the gen eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SectionNormMultipleAgree.lean#L75-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SectionNormMultipleAgree.lean#L75-L120

import Mathlib
import Definitions.hex_be.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinOrderIff
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_38.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SectionNormMultipleAgree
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeneratorsCompare
open GlobalTheory GlobalTheory.RigPullExp
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
  (F : Type) [Field F] [Algebra (FractionRing V) F]

theorem GlobalTheory.RigPullExp.gen_eq (hG : GlobalFnsSt) (U : UnifPre (maximalIdeal V) D A G) (φ : G ⟶ G) (k N : ℕ) (hN : 0 < N)
    (u : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![gK, endK φ ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hu : u.IsGen)
    (hc : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ u unitK)
      (LB.pullGen U.LG.L _ _ (GeneratorPullback.powGen U.LG.L _ _ U.LG.rig (k * (N - 1))) (jK V)))
    (α : LB.Gen (LB.LinComb U.LG.L (K := Fin 2)
      ![(snd (TF (R := V) F) G).left, (snd (TF (R := V) F) G ≫ φ).left] ![((k * N : ℕ) : ℤ), -(k : ℤ)]))
    (hα : α.IsGen)
    (hc' : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ α (ptSecT G (1 : TF (R := V) F ⟶ G)).left)
      (rigT G U.LG.L U.LG.rig (TF (R := V) F) (((k * N : ℕ) : ℤ) - k)))
    (y : (UnifPre.GF (G := G) F).left) (J) (hJ : Good U.LG.L y J) :
    val α (RigidNormaliserGenerators.cmp G F) y J = val u (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left y J := by sorry
