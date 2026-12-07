-- Prove2me | Theorems.hex_e5.hex_26.Thm_GlobalTheory_TracePairingBasisChange_pair_eq_trace
-- name    : GlobalTheory.TracePairingBasisChange.pair_eq_trace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:32.365507+00:00
-- url     : https://prove2.me/theorems/e5262988-a66e-5ca1-a2bb-7e8c321b0977
-- title:
--   Trace Pairing Basis Change: pair eq trace
-- statement:
--   The Trace Pairing Basis Change construction uses the pair eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairChangeBasis.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairChangeBasis.lean#L9-L13

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_46.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTraceSupportedAtSplitPlaceStatement
import Definitions.hex_80.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairChangeBasis
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TracePairingBasisChange
open Matrix

theorem GlobalTheory.TracePairingBasisChange.pair_eq_trace {K : Type} [Field K] {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) K) :
    GlobalTheory.FlipMatch.pairM X Y = Matrix.trace (Xᵀ * Y) := by sorry
