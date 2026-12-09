-- Prove2me | Theorems.hex_f4.hex_75.Thm_GlobalTheory_Unf_TermLaw_mixS_nB_zero
-- name    : GlobalTheory.Unf.TermLaw.mixS_nB_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:27:57.597764+00:00
-- url     : https://prove2.me/theorems/f475cee1-f058-588e-9996-aa7ddae91654
-- title:
--   Term Law: mix S n B zero
-- statement:
--   The Term Law construction uses the mix S n B zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MixedThetaSeriesTermsLawsUnipotentRational.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MixedThetaSeriesTermsLawsUnipotentRational.lean#L51-L54

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_7d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittSourceProofStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelCentralTermsViaGramMatricesStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedThetaSeriesTermsLawsUnipotentRational
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.TermLaw
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {V V₀ W : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) {χW : (AE D)ˣ →* Circle}
  {om : Om V W} {om' : Om V₀ W} {μ : Measure (Mx D W.rank ρ)} {𝓕 : Set (Mx D W.rank ρ)} {f : WO V W → ℂ}

theorem GlobalTheory.Unf.TermLaw.mixS_nB_zero (hF : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.FormulasS d ψ χW om om' μ 𝓕 f) (b : Mx D ρ V₀.rank)
    (x : Mx D W.rank ρ) : d.mixS W ψ μ 𝓕 (om (d.nB b, 1) f) x 0 = d.mixS W ψ μ 𝓕 f x (x ⬝ b) := by sorry
