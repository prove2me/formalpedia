-- Prove2me | Theorems.hex_dd.hex_0b.Thm_GlobalTheory_DescNorm_descentDatum_of_additive
-- name    : GlobalTheory.DescNorm.descentDatum_of_additive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:26:42.225118+00:00
-- url     : https://prove2.me/theorems/dd0bbba1-4f15-5584-9fbb-029e493beb1f
-- title:
--   Desc Norm: descent Datum of additive
-- statement:
--   The Desc Norm construction uses the descent Datum of additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentDatumAdditiveLineBundleIsogeny.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentDatumAdditiveLineBundleIsogeny.lean#L27-L39

import Mathlib
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZbLeftWhiskerRight
import Definitions.hex_d8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumCompatibleOfLineBundleIsoStatement
import Definitions.hex_55.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackFstSndOfAdditiveTrivialKernStatement
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentCocycleDefectOfCompatibleStatement
import Definitions.hex_8d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalUnitTripleFibreProductInvariantSetGroupCooStatement
import Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUnitTwistNormaliseDescentFamilyStatement
import Definitions.hex_9d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentCocycleDefectNormalisedEqOneStatement
import Definitions.hex_2f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogeny
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.DescNorm

theorem GlobalTheory.DescNorm.descentDatum_of_additive : ∀ (K : Type) [Field K] [IsAlgClosed K] (A A' B : Over (Sp K)) [GrpObj A] [GrpObj A'] [GrpObj B] (q : A ⟶ A') (P : LB (A ⊗ B).left), IsAbelianScheme A → IsAbelianScheme A' → IsAbelianScheme B → IsMonHom q → IsFinite q.left → Flat q.left → Surjective q.left → P.IsLB → IsAdditive P → Triv (ev P (𝟙 A) (1 : A ⟶ B)) → (∀ (T : Over (Sp K)) (x : T ⟶ A), x ≫ q = 1 → Triv (ev P (fst T B ≫ x) (snd T B))) → ∃ φ : ∀ i j, Γ(pullback (q ▷ B).left (q ▷ B).left, GlobalTheory.LBDescent.chart (q ▷ B).left P i j)ˣ, GlobalTheory.LBDescent.DescCompat (q ▷ B).left P φ ∧ GlobalTheory.LBDescent.DescCocycle (q ▷ B).left P φ := by sorry
