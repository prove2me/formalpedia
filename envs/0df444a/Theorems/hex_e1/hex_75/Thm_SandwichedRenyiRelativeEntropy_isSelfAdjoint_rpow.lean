-- Prove2me | Theorems.hex_e1.hex_75.Thm_SandwichedRenyiRelativeEntropy_isSelfAdjoint_rpow
-- name    : SandwichedRenyiRelativeEntropy.isSelfAdjoint_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:26:47.947445+00:00
-- url     : https://prove2.me/theorems/e1756c4f-1d01-5c6c-83d1-1074502f5f7d
-- title:
--   Sandwiched Renyi Relative Entropy: is Self Adjoint rpow
-- statement:
--   rpow self-adjointness for positive operators.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L129-L131
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L129-L131

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.isSelfAdjoint_rpow {σ : B ℋ} (_hσ : σ.IsPositive) (s : ℝ) :
    IsSelfAdjoint (CFC.rpow σ s) := by sorry
