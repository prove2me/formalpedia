-- Prove2me | Theorems.hex_fa.hex_d9.Thm_GlobalTheory_T_cokernel_sequence_operator_sequence
-- name    : GlobalTheory.T.cokernel_sequence_operator_sequence
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:21:28.695112+00:00
-- url     : https://prove2.me/theorems/fad90cba-2510-5ae0-a467-6cf04c9a48e0
-- title:
--   T: cokernel sequence operator sequence
-- statement:
--   The T construction uses the cokernel sequence operator sequence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSequenceOperatorSequenceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSequenceOperatorSequenceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequence
import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_72.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequenceStatement
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cokernel_sequence_operator_sequence : ∀ {X : AlgebraicGeometry.Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules} {T : Fin (k + 1) → ∀ e, M e ⟶ M (e + 1)} {d : ℕ} (hM : GlobalTheory.CompanionTheory.GE.OpSeq (k + 1) M T d), GlobalTheory.CompanionTheory.GE.OpSeq k (GlobalTheory.CompanionTheory.GE.UV.cokSeq M T) (GlobalTheory.CompanionTheory.GE.UV.cokOps hM.comm) d := by sorry
