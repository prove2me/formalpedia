-- Prove2me | Theorems.hex_db.hex_de.Thm_GlobalTheory_CapelliLead_pt_sum
-- name    : GlobalTheory.CapelliLead.pt_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:25:14.789478+00:00
-- url     : https://prove2.me/theorems/dbdef455-f675-570d-ad67-d1d15d073fe5
-- title:
--   Capelli Lead: pt sum
-- statement:
--   The Capelli Lead construction uses the pt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftConjLastMinorMulRadialPairTerm.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftConjLastMinorMulRadialPairTerm.lean#L104-L111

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
open GlobalTheory GlobalTheory.CapelliLead
open Matrix Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.TL
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {R : Type} [CommRing R] [Algebra ℂ R]

theorem GlobalTheory.CapelliLead.pt_sum {ι : Type} (s : Finset ι) {d : ℕ} {f : ι → ℂ → A} {c : ι → A} (h : ∀ i ∈ s, PT d (f i) (c i)) :
    PT d (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, c i) := by sorry
