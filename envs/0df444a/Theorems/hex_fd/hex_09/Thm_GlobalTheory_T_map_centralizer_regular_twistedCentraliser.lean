-- Prove2me | Theorems.hex_fd.hex_09.Thm_GlobalTheory_T_map_centralizer_regular_twistedCentraliser
-- name    : GlobalTheory.T.map_centralizer_regular_twistedCentraliser
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:30:31.390297+00:00
-- url     : https://prove2.me/theorems/fd092ca0-9954-503d-a164-7ba919e78fa5
-- title:
--   T: map centralizer regular twisted Centraliser
-- statement:
--   The T construction uses the map centralizer regular twisted Centraliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCentralizerRegularTwistedCentraliserStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCentralizerRegularTwistedCentraliserStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCentralizerRegularTwistedCentraliser
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_61.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCentralizerRegularTwistedCentraliserStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.map_centralizer_regular_twistedCentraliser : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (r : ℕ) (γ : Gp G) (δ z : Gr G r), 0 < r → regular₂ G γ → IsNrm G r γ δ z → (Subgroup.centralizer {γ}).map (carry G r z) = GlobalTheory.BCT.twCent (sigG G r) δ := by sorry
