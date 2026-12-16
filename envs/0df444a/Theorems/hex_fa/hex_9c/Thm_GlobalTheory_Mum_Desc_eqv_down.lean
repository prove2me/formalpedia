-- Prove2me | Theorems.hex_fa.hex_9c.Thm_GlobalTheory_Mum_Desc_eqv_down
-- name    : GlobalTheory.Mum.Desc.eqv_down
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:10:09.002361+00:00
-- url     : https://prove2.me/theorems/fa9c2820-28a6-5428-96ee-665e54e431e6
-- title:
--   Desc: eqv down
-- statement:
--   The Desc construction uses the eqv down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvDown.lean#L28-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvDown.lean#L28-L87

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointsAlgClosureFractionRingBijectiveStatement
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfLaws
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_InVVwIffOfNotTorsion
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsSurjectiveOfLargerAlgClosedFieldStatement
import Definitions.hex_0f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntertwiningBijectiveOfFieldBaseChangeStatement
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearMapTorsionPointSymmetricFrameOperatoStatement
import Definitions.hex_fe.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtensionStatement
import Definitions.hex_32.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearMapThetaGroupActionSectionsStatement
import Definitions.hex_35.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupSymmetricLiftActionFieldExtensionStatement
import Definitions.hex_d8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundlePowSectionsAlgClosureFieldBaseChangeStatement
import Definitions.hex_b9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqvDown
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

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
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Desc

theorem GlobalTheory.Mum.Desc.eqv_down : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R))
    (A : PolAV (Sp (FractionRing R))) (N : ℕ), Odd N → ∀ (lab : QkPt D.toPre (Kb R) N → (TFK (R := R) (Kb R) ⟶ A.A))
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (em : Kb R →ₐ[FractionRing R] F) lab' E',
    LabExt em lab lab' → Eqv D.toPre A F N lab' E' → ∃ E, Eqv D.toPre A (Kb R) N lab E := by sorry
