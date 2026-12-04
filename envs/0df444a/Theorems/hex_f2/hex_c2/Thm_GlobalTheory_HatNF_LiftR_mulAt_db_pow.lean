-- Prove2me | Theorems.hex_f2.hex_c2.Thm_GlobalTheory_HatNF_LiftR_mulAt_db_pow
-- name    : GlobalTheory.HatNF.LiftR.mulAt_db_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:24:36.634126+00:00
-- url     : https://prove2.me/theorems/f2c2e0f5-1afd-56ca-a278-3518b89861e7
-- title:
--   Lift R: mul At db pow
-- statement:
--   The Lift R construction uses the mul At db pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftConjLastMinorMulRadialPairTerm.lean#L708-L718
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftConjLastMinorMulRadialPairTerm.lean#L708-L718

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_a0.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_SumFourCommVersion
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_01.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftConjLastMinorMulRadialPairTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.LiftR
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
open scoped ContDiff
noncomputable section
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB MeasureTheory
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
  {Bs : B.RealPlaceData P.k P.r Wp Wq} {ε : ℝ}

theorem GlobalTheory.HatNF.LiftR.mulAt_db_pow (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (L : LevelData (RA P Bs) P.r)
    (hL : Q.IsActualLevel X L) (n : ℕ) {x : (Fin P.r → ℂ) × Mx P.k P.r} (hx : x ∈ DomR P.k P.r Bs.z Bs.z') :
    MulAt x (L.Db ^ n).1 (dBar P.k P.r Bs.z Bs.z' (wCell P.k P.r (Fin.last P.r) x.1 * x.2) ^ n) := by sorry
