-- Prove2me | Theorems.hex_fa.hex_18.Thm_GlobalTheory_T_kaehler_finrank_fraction_field
-- name    : GlobalTheory.T.kaehler_finrank_fraction_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:35.505188+00:00
-- url     : https://prove2.me/theorems/fa1857fa-de0a-4641-8dc4-0efafbf13bdc
-- title:
--   T: kaehler finrank fraction field
-- statement:
--   The T construction uses the kaehler finrank fraction field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerFinrankFractionFieldStatement.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerFinrankFractionFieldStatement.lean#L5-L11

import Mathlib
import Definitions.hex_5c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerFinrankFractionField
import Mathlib
import Definitions.hex_dd.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerFinrankFractionFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kaehler_finrank_fraction_field : ∀ (S T K L : Type) [CommRing S] [CommRing T] [Field K] [Field L] [Algebra S T] [Algebra S K]
    [Algebra S L] [Algebra T L] [Algebra K L] [IsScalarTower S T L] [IsScalarTower S K L]
    [IsFractionRing S K] [IsFractionRing T L] (m : ℕ) (w : Fin m → T),
    LinearIndependent T (fun i => KaehlerDifferential.D S T (w i)) →
    Submodule.span T (Set.range fun i => KaehlerDifferential.D S T (w i)) = ⊤ →
    Module.finrank L (KaehlerDifferential K L) = m := by sorry
