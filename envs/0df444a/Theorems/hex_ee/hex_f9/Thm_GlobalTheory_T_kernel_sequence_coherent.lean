-- Prove2me | Theorems.hex_ee.hex_f9.Thm_GlobalTheory_T_kernel_sequence_coherent
-- name    : GlobalTheory.T.kernel_sequence_coherent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:10:03.604534+00:00
-- url     : https://prove2.me/theorems/eef9fec9-abea-5301-bdf0-8e8dd79e47b0
-- title:
--   T: kernel sequence coherent
-- statement:
--   The T construction uses the kernel sequence coherent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelSequenceCoherentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelSequenceCoherentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cf.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSequenceCoherent
import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_1e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSequenceCoherentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernel_sequence_coherent : ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] {k : ℕ} {M : ℕ → X.Modules} {T : Fin k → ∀ e, M e ⟶ M (e + 1)} {d : ℕ}, OpSeq k M T d → ∀ e, IsCoherent (KerSeq.kerSeq T d e) := by sorry
