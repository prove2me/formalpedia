-- Prove2me | Theorems.hex_fe.hex_48.Thm_SandwichedRenyiRelativeEntropy_suppLE_of_pdSetLM_right
-- name    : SandwichedRenyiRelativeEntropy.suppLE_of_pdSetLM_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:54:00.50276+00:00
-- url     : https://prove2.me/theorems/fe482cac-80d9-593c-a580-3572ce26f990
-- title:
--   Sandwiched Renyi Relative Entropy: supp LE of pd Set LM right
-- statement:
--   The support condition `SupportLE ρ σ` holds trivially when `σ ∈ pdSetLM`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/Support.lean#L30-L45
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/Support.lean#L30-L45

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState
universe u

theorem SandwichedRenyiRelativeEntropy.suppLE_of_pdSetLM_right
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    (ρ : L ℋ) {σ : L ℋ} (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    SupportLE ρ σ := by sorry
