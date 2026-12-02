-- Prove2me | Theorems.hex_fd.hex_38.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_uniformLowerBound_iff
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_uniformLowerBound_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:02.024162+00:00
-- url     : https://prove2.me/theorems/fd385ae4-1bf6-5f02-a86d-911f08e15d8d
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM uniform Lower Bound iff
-- statement:
--   Membership in `pdSetLM` is equivalent to a uniform positive lower bound
--   by a positive real multiple of the identity.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L70-L97
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L70-L97

import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.pdSetLM_uniformLowerBound_iff [Nontrivial ℋ] (A : L ℋ) :
    A ∈ pdSetLM (ℋ := ℋ) ↔
      ∃ ε : ℝ, 0 < ε ∧ ((ε : ℂ) • (1 : L ℋ)) ≤ A := by sorry
