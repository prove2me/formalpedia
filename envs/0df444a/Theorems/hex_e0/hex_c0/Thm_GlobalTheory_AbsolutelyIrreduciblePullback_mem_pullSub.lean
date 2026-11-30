-- Prove2me | Theorems.hex_e0.hex_c0.Thm_GlobalTheory_AbsolutelyIrreduciblePullback_mem_pullSub
-- name    : GlobalTheory.AbsolutelyIrreduciblePullback.mem_pullSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:17:54.345794+00:00
-- url     : https://prove2.me/theorems/e0c02cb9-3da3-522c-abf8-1c65cdc6d64e
-- title:
--   Absolutely Irreducible Pullback: mem pull Sub
-- statement:
--   The Absolutely Irreducible Pullback construction uses the mem pull Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L32-L34

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbsolutelyIrreduciblePullback
open Formalism.MainNotions.N

theorem GlobalTheory.AbsolutelyIrreduciblePullback.mem_pullSub {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (W : Submodule L (Fin n → L)) (v : Fin n → K) : v ∈ pullSub f W ↔ f ∘ v ∈ W := by sorry
