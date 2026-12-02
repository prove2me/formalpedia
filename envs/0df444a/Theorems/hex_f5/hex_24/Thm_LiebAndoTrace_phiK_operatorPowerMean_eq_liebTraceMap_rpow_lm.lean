-- Prove2me | Theorems.hex_f5.hex_24.Thm_LiebAndoTrace_phiK_operatorPowerMean_eq_liebTraceMap_rpow_lm
-- name    : LiebAndoTrace.phiK_operatorPowerMean_eq_liebTraceMap_rpow_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:07.581166+00:00
-- url     : https://prove2.me/theorems/f5249621-68fa-5285-8bec-f5a2f34c98fd
-- title:
--   Lieb Ando Trace: phi K operator Power Mean eq lieb Trace Map rpow lm
-- statement:
--   The HS power mean with general β reduces to the β=1 identification.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsDirect.lean#L510-L527
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsDirect.lean#L510-L527

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_1b.hex_64.Def_Quantum_TraceInequality_LiebAndo_TraceMapLM
import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
attribute [local instance] LiebAndoTrace.linearTraceNonnegSpectrumClass
variable [Nontrivial ℋ]

theorem LiebAndoTrace.phiK_operatorPowerMean_eq_liebTraceMap_rpow_lm {q β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (K A B : L ℋ)
    (hA : A ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ))
    (hB : B ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ)) :
    phiK K.toContinuousLinearMap
      (operatorPowerMean (ℋ := HSOp ℋ) q β
        (leftMulHS A.toContinuousLinearMap) (rightMulHS B.toContinuousLinearMap)) =
      liebTraceMap q K A (B ^ β) := by sorry
