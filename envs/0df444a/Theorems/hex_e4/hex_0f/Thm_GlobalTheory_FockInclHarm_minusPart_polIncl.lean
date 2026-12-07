-- Prove2me | Theorems.hex_e4.hex_0f.Thm_GlobalTheory_FockInclHarm_minusPart_polIncl
-- name    : GlobalTheory.FockInclHarm.minusPart_polIncl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:49:11.067927+00:00
-- url     : https://prove2.me/theorems/e40fd3ba-2680-5b6e-b368-be6c0f70d732
-- title:
--   Fock Incl Harm: minus Part pol Incl
-- statement:
--   The Fock Incl Harm construction uses the minus Part pol Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicPolynomialsInclusionLe.lean#L134-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicPolynomialsInclusionLe.lean#L134-L172

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_da.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialsInclusionLe
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl
noncomputable section
open GlobalTheory GlobalTheory.FockInclHarm
open MvPolynomial
variable {P Q R S : ℕ}

theorem GlobalTheory.FockInclHarm.minusPart_polIncl (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) {Z : Mat (R + 1) (S + 1)} (hZ : IsPC Z)
    (f : Pol P Q R S) :
    minusPart (fockAct2 P Q (R + 1) (S + 1) Z) (polIncl P Q r₀ s₀ f) =
      polIncl P Q r₀ s₀ (minusPart (fockAct2 P Q R S (Z.submatrix (skipIx r₀ s₀) (skipIx r₀ s₀))) f) := by sorry
