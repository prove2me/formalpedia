-- Prove2me | Theorems.hex_e5.hex_6c.Thm_GlobalTheory_OneBasis_UnitValue_exists_frm_cast
-- name    : GlobalTheory.OneBasis.UnitValue.exists_frm_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:13.962958+00:00
-- url     : https://prove2.me/theorems/e56cb801-7cb7-5127-9a02-c9ae622b23f3
-- title:
--   Unit Value: exists frm cast
-- statement:
--   The Unit Value construction uses the exists frm cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorsionPointUnitValuePrimitiveIntegralFami.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorsionPointUnitValuePrimitiveIntegralFami.lean#L67-L71

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_8a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointPrimitiveComponentValuationZerStatement
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffRecoveryByTorsionAverages
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_12.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTermsStatement
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_b9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointUnitValuePrimitiveIntegralFami
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnitValue
open GlobalTheory.TorusExt GlobalTheory.UT.WeightValue GlobalTheory.UT.CoefBasic
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} {hϖ : Irreducible ϖ}
  {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} {hv : ValOver ϖ F v}

theorem GlobalTheory.OneBasis.UnitValue.exists_frm_cast {k : ℕ} {b b' : TF (R := V) F ⟶ D.toPre.P.A} (hb : b' = b) (w : Frm D.toPre F k b) (hw : w.IsGen)
    (h0 : GenV hϖ hv w 0) : ∃ w' : Frm D.toPre F k b', w'.IsGen ∧ GenV hϖ hv w' 0 ∧
      ∀ z J, Good D.toPre.P.L z J → val w' (𝟙 _) z J = val w (𝟙 _) z J := by sorry
