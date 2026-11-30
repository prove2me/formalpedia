-- Prove2me | Theorems.hex_e2.hex_0a.Thm_UpperTheory_N_Cyc_val_index_le
-- name    : UpperTheory.N.Cyc.val_index_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:21.20393+00:00
-- url     : https://prove2.me/theorems/e20a1623-5ea1-4eb6-a807-e60e9132a522
-- title:
--   Cyc: val index le
-- statement:
--   The Cyc construction uses the val index le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L117-L124

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.N.Cyc.val_index_le {N : ℕ} (hN : 0 < N) (d : ℕ) :
    padicValNat l (Module.finrank ℚ_[l] ↥(Kc l (Nat.lcm l N) (lcm_pos hN)).1 / d) ≤ Nat.log l N + 1 := by sorry
