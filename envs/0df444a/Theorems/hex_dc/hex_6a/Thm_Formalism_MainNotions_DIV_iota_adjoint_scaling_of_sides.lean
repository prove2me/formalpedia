-- Prove2me | Theorems.hex_dc.hex_6a.Thm_Formalism_MainNotions_DIV_iota_adjoint_scaling_of_sides
-- name    : Formalism.MainNotions.DIV.iota_adjoint_scaling_of_sides
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:50:57.82648+00:00
-- url     : https://prove2.me/theorems/dc6a942c-5a63-507a-a279-00ee6b49a57a
-- title:
--   DIV: iota adjoint scaling of sides
-- statement:
--   The DIV construction uses the iota adjoint scaling of sides property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L663-L671
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L663-L671

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.DIV.iota_adjoint_scaling_of_sides (D : D7) (Z : DivX D) (h : Formalism.MainNotions.InnerProductFormulaField.PointsLemma D Z) :
    (∀ μ, Function.Bijective (Formalism.MainNotions.LocalQuadraticParts.iotaQ D μ)) ∧
    (0 < Z.kapR D.what₂.embLL ∧ ∃ ρ : D.what₂.Tup → ℝ, ρ D.what₂.mu0 = 1 ∧ (∀ μ, 0 < ρ μ) ∧
    ∀ μ (σ : Fin D.what₂.Drows),
      (Formalism.MainNotions.LocalQuadraticParts.iotaQ D μ ∘ₗ LinearMap.adjoint (Formalism.MainNotions.LocalQuadraticParts.iotaQ D μ)) (D.what₂.onb σ) =
        ((Z.kapR D.what₂.embLL * ρ μ * ∏ j ∈ SizeData₂.lifts D, D.what₂.lamP μ j (D.what₂.ft σ) : ℝ) : ℂ) •
          D.what₂.onb σ) := by sorry
