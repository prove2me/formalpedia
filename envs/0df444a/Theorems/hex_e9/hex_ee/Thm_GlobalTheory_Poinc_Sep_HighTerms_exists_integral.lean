-- Prove2me | Theorems.hex_e9.hex_ee.Thm_GlobalTheory_Poinc_Sep_HighTerms_exists_integral
-- name    : GlobalTheory.Poinc.Sep.HighTerms.exists_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:57:28.975119+00:00
-- url     : https://prove2.me/theorems/e9ee7326-1c48-5ec4-a011-a65f8e5b368c
-- title:
--   High Terms: exists integral
-- statement:
--   The High Terms construction uses the exists integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModelMemberTermMemMaximalIdeal.lean#L24-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModelMemberTermMemMaximalIdeal.lean#L24-L70

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_c1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemberTermsIntegralUnitShift
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberTermsIsThetaTermsTorsionFrames
import Definitions.hex_b8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalTorsionPointLiftSectionTorusExtension
import Definitions.hex_1a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantPointDescendsToSection
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_7f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelMemberTermMemMaximalIdeal
import Theorems.hex_04.hex_ef.Thm_GlobalTheory_FormalGeneric_exists_integral
import Theorems.hex_c1.hex_53.Thm_GlobalTheory_RatioExt_exists_integral
import Theorems.hex_04.hex_02.Thm_GlobalTheory_RayFieldCompare_exists_integral
import Theorems.hex_f4.hex_2f.Thm_GlobalTheory_UU_ExpTotal_exists_integral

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
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.HighTerms
attribute [local instance] GlobalTheory.TorusExt.gtGroup

theorem GlobalTheory.Poinc.Sep.HighTerms.exists_integral (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (hV : IsCN V)
    (D : DegData V (maximalIdeal V)) (A : PolAV (Sp (FractionRing V))) (G : Over (Sp V)) [GrpObj G] [IsCommMonObj G]
    (U : Unif (maximalIdeal V) D A G) (N : ℕ) (hN : 1 ≤ N) (g' : GtPtF D.toPre (FractionRing V))
    (ho : ∃ o, GtPtF.IsNsmul N g' o ∧ o.IsZero) :
    ∃ g : GtPt D.toPre (𝟙_ (Over (Sp V))),
      GtPt.IsPullF (FractionRing V) (toUnit (TF (R := V) (FractionRing V))).left g g' := by sorry
