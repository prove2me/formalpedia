-- Prove2me | Theorems.hex_ee.hex_95.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_exists_deg_eq_add
-- name    : GlobalTheory.CurveRootGeometry.QuotDeg.exists_deg_eq_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:49:40.419117+00:00
-- url     : https://prove2.me/theorems/ee9577cc-be03-5bc4-8e8e-a088d5c2c0b5
-- title:
--   Quot Deg: exists deg eq add
-- statement:
--   The Quot Deg construction uses the exists deg eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L17-L33

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_08.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubDegsFreeModuleNonpos
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.QuotDeg
open GlobalTheory.QCoh (IsFiniteQC)
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]

theorem GlobalTheory.CurveRootGeometry.QuotDeg.exists_deg_eq_add (hC : IsProjCurve k C) {B Q : C.Modules} [IsFiniteQC Q] (p : B ⟶ Q)
    {G : C.Modules} {i : G ⟶ B} (hi : IsCohSub i) :
    ∃ a ∈ subDegs k (kernel p), ∃ b ∈ subDegs k Q, deg k G = a + b := by sorry
