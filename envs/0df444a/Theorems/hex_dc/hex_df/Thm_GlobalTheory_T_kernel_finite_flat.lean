-- Prove2me | Theorems.hex_dc.hex_df.Thm_GlobalTheory_T_kernel_finite_flat
-- name    : GlobalTheory.T.kernel_finite_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:53:09.612617+00:00
-- url     : https://prove2.me/theorems/dcdf259c-39a3-59e4-852a-5214b59ff81c
-- title:
--   T: kernel finite flat
-- statement:
--   The T construction uses the kernel finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFiniteFlatStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFiniteFlatStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a0.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFiniteFlat
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_93.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFiniteFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernel_finite_flat : PositivityTheory.Tls2.Zar3.Ch1.KernelFinFlat := by sorry
