-- Prove2me | Theorems.hex_e8.hex_8b.Thm_Formalism_L2_PairingIndexBounds_Mv_altE_add_left
-- name    : Formalism.L2.PairingIndexBounds.Mv.altE_add_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:29:26.2093+00:00
-- url     : https://prove2.me/theorems/e88b5946-4fbc-5e00-a512-80ca250c0d57
-- title:
--   Mv: alt E add left
-- statement:
--   The Mv construction uses the alt E add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L14-L15

import Definitions.hex_d6.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_GenModelXi
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Theorems.hex_38.hex_a1.Thm_Formalism_L2_Th1_F_SemicharacterPairingLemmas_altE_add_left
import Theorems.hex_5e.hex_12.Thm_Formalism_L2_Th1_H_Inv_altE_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Mv.altE_add_left (H : Sesq V) (a a' b : V) : altE H (a + a') b = altE H a b + altE H a' b := by sorry
