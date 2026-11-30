-- Prove2me | Theorems.hex_fa.hex_d8.Thm_GlobalTheory_HilbAff_chart_represents
-- name    : GlobalTheory.HilbAff.chart_represents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:52.644386+00:00
-- url     : https://prove2.me/theorems/fad86466-c76b-41d6-9212-50bfa812b61d
-- title:
--   Hilb Aff: chart represents
-- statement:
--   The Hilb Aff construction uses the chart represents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertChartRepresentable.lean#L102-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertChartRepresentable.lean#L102-L133

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
import Definitions.hex_d2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorBasisCriterion
import Definitions.hex_ef.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorToSubschemeSectionsRestricStatement
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealsEqOfSpanIndependent
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingMapFromAffineOpens
import Definitions.hex_93.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisQuotientTensorBaseChangeStatement
import Definitions.hex_53.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertTensorToSubschemeSectionsSurjectiveStatement
import Definitions.hex_14.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafEqOfKerTensorToSubschemeSectionsStatement
import Definitions.hex_b6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMapStatement
import Definitions.hex_6a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatRankClosedSubschemeOfQuotientBasisStatement
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomAffineHilbertBaseSectionRingHomStatement
import Definitions.hex_86.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertChartRepresentable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HilbAff
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

theorem GlobalTheory.HilbAff.chart_represents (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ)
    (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) :
    ∃ (X : Scheme.{0}) (x : (functor A B r).obj (op X)), IsAffine X ∧ LocallyOfFiniteType x.1 ∧
      Basic A B e σ x ∧ ∀ (Z : Scheme.{0}) (y : (functor A B r).obj (op Z)), Basic A B e σ y →
        ∃! g : Z ⟶ X, (functor A B r).map g.op x = y := by sorry
