-- Prove2me | Theorems.hex_f4.hex_c4.Thm_GlobalTheory_NormExact_hasDerivAt_line_mul
-- name    : GlobalTheory.NormExact.hasDerivAt_line_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:37:24.297111+00:00
-- url     : https://prove2.me/theorems/f4c4b040-a6dd-5dcb-8377-403dd6af6c46
-- title:
--   Norm Exact: has Deriv At line mul
-- statement:
--   The Norm Exact construction uses the has Deriv At line mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFockVacuumOfReadsGaussianEntire.lean#L30-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFockVacuumOfReadsGaussianEntire.lean#L30-L46

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockVacuumOfReadsGaussianEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormExact
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped ComplexConjugate
variable {D : D7}

theorem GlobalTheory.NormExact.hasDerivAt_line_mul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (E Φ : V → ℂ)
    (hE : Differentiable ℝ E) (hΦ : Differentiable ℝ Φ) (K : ℂ) (z v : V) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * K) * (E (z + t • v) * Φ (z + t • v)))
      (K * (E z * Φ z) + (fderiv ℝ E z v * Φ z + E z * fderiv ℝ Φ z v)) 0 := by sorry
