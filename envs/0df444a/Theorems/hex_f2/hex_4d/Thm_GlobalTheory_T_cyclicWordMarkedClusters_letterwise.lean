-- Prove2me | Theorems.hex_f2.hex_4d.Thm_GlobalTheory_T_cyclicWordMarkedClusters_letterwise
-- name    : GlobalTheory.T.cyclicWordMarkedClusters_letterwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:28:54.700283+00:00
-- url     : https://prove2.me/theorems/f24d0d3a-adcc-5dd5-93f8-365969e48c8d
-- title:
--   T: cyclic Word Marked Clusters letterwise
-- statement:
--   The T construction uses the cyclic Word Marked Clusters letterwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersLetterwiseStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersLetterwiseStatement.lean#L9-L10

import Mathlib
import Definitions.hex_66.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersLetterwise
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersLetterwiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cyclicWordMarkedClusters_letterwise : ∀ {n : ℕ} (th : ZMod n → Prop) (j : ℕ), Clusters th j → ∀ t, th t → (∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ th (t - k)) ∨ ∃ d : ℕ, 1 ≤ d ∧ d ≤ j ∧ th (t - d) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ d + j → k ≠ d → ¬ th (t - k) := by sorry
