-- Prove2me | Theorems.hex_f8.hex_ac.Thm_GroundTheory_Automorphic_finite_rat_bounded
-- name    : GroundTheory.Automorphic.finite_rat_bounded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:38.233403+00:00
-- url     : https://prove2.me/theorems/f8acbfae-ec06-55ec-8153-1e53339fc6fe
-- title:
--   Automorphic: finite rat bounded
-- statement:
--   The Automorphic construction uses the finite rat bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L70-L89

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace

theorem GroundTheory.Automorphic.finite_rat_bounded (c : ℤ) (hc : c ≠ 0) (M : ℚ) :
    {q : ℚ | (∃ n : ℤ, (c : ℚ) * q = n) ∧ |q| ≤ M}.Finite := by sorry
