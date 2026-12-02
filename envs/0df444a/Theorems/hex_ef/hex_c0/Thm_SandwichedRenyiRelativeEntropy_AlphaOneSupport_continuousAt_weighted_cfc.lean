-- Prove2me | Theorems.hex_ef.hex_c0.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuousAt_weighted_cfc
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuousAt_weighted_cfc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:45.843162+00:00
-- url     : https://prove2.me/theorems/efc0ab16-4ec7-5074-add8-a779c127ab73
-- title:
--   Alpha One Support: continuous At weighted cfc
-- statement:
--   Joint CFC continuity on a varying PSD operator, with a locally bounded spectrum.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportContinuity.lean#L10-L42
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportContinuity.lean#L10-L42

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuousAt_weighted_cfc {A : ℝ × ℝ → B H}
    (hA : ContinuousAt A (1, 1)) (hAnn : ∀ p, 0 ≤ A p) :
    ContinuousAt (fun p : ℝ × ℝ => cfc (weightedScalar p.2) (A p)) (1, 1) := by sorry
