-- Prove2me | Theorems.hex_f9.hex_76.Thm_GlobalTheory_T_fockPolynomialVector_injective_nonzeroVacuum
-- name    : GlobalTheory.T.fockPolynomialVector_injective_nonzeroVacuum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:15:13.161131+00:00
-- url     : https://prove2.me/theorems/f976c198-6d43-5f4c-b0df-aa56970d10f9
-- title:
--   T: fock Polynomial Vector injective nonzero Vacuum
-- statement:
--   The T construction uses the fock Polynomial Vector injective nonzero Vacuum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorInjectiveNonzeroVacuumStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorInjectiveNonzeroVacuumStatement.lean#L18-L19

import Mathlib
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorInjectiveNonzeroVacuum
import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_07.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeries
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_c5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormRationality
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_54.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorInjectiveNonzeroVacuumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fockPolynomialVector_injective_nonzeroVacuum : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (B : C.Bas), C.IsB B → ∀ f, C.IsTh f → C.IsFock B f → f ≠ 0 → Function.Injective (C.fvec B f) := by sorry
