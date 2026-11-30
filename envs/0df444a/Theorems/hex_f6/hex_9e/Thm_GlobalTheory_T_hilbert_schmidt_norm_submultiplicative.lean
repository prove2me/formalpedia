-- Prove2me | Theorems.hex_f6.hex_9e.Thm_GlobalTheory_T_hilbert_schmidt_norm_submultiplicative
-- name    : GlobalTheory.T.hilbert_schmidt_norm_submultiplicative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:39:03.419457+00:00
-- url     : https://prove2.me/theorems/f69e8f73-d87b-58ea-af5f-c839e4d9355c
-- title:
--   T: hilbert schmidt norm submultiplicative
-- statement:
--   The T construction uses the hilbert schmidt norm submultiplicative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HilbertSchmidtNormSubmultiplicativeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HilbertSchmidtNormSubmultiplicativeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HilbertSchmidtNormSubmultiplicative
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_82.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HilbertSchmidtNormSubmultiplicativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbert_schmidt_norm_submultiplicative : ∀ {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℂ), Formalism.REAL.hs (P * Q) ≤ Formalism.REAL.hs P * Formalism.REAL.hs Q := by sorry
