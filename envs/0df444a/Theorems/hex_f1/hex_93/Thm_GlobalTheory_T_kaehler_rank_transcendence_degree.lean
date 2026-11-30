-- Prove2me | Theorems.hex_f1.hex_93.Thm_GlobalTheory_T_kaehler_rank_transcendence_degree
-- name    : GlobalTheory.T.kaehler_rank_transcendence_degree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:30:05.393035+00:00
-- url     : https://prove2.me/theorems/f1936530-15f1-4a77-9508-7a629e8a09c5
-- title:
--   T: kaehler rank transcendence degree
-- statement:
--   The T construction uses the kaehler rank transcendence degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerRankTranscendenceDegreeStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerRankTranscendenceDegreeStatement.lean#L5-L8

import Mathlib
import Definitions.hex_8c.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerRankTranscendenceDegree
import Mathlib
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerRankTranscendenceDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kaehler_rank_transcendence_degree : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (I : Type) [Fintype I] (u : I → L),
    AlgebraicIndependent K u → IntermediateField.adjoin K (Set.range u) = ⊤ →
    Module.finrank L (KaehlerDifferential K L) = Fintype.card I := by sorry
