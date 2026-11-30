-- Prove2me | Theorems.hex_e5.hex_0a.Thm_GlobalTheory_DirectedNoeth_mem_sup_pow_of_algebraMap_mem
-- name    : GlobalTheory.DirectedNoeth.mem_sup_pow_of_algebraMap_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:14.3192+00:00
-- url     : https://prove2.me/theorems/e50a240b-57f0-5ebe-9f07-69dec921fb91
-- title:
--   Directed Noeth: mem sup pow of algebra Map mem
-- statement:
--   The Directed Noeth construction uses the mem sup pow of algebra Map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnion.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnion.lean#L53-L70

import Mathlib
import Definitions.hex_a0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsNoetherianRingOfIsAdicComplete
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.DirectedNoeth
variable {S : Type} [CommRing S] [IsLocalRing S]

theorem GlobalTheory.DirectedNoeth.mem_sup_pow_of_algebraMap_mem (K : Ideal S) (x : S)
    (hx : algebraMap S (AdicCompletion (maximalIdeal S) S) x ∈
      K.map (algebraMap S (AdicCompletion (maximalIdeal S) S))) (n : ℕ) :
    x ∈ K ⊔ maximalIdeal S ^ n := by sorry
