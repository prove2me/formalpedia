-- Prove2me | Theorems.hex_dd.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_one_le_lam
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.one_le_lam
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:54:55.244835+00:00
-- url     : https://prove2.me/theorems/dd21fccd-4bb4-5ff0-ad7e-fffa923fe69c
-- title:
--   Ramified Coefficient Chains: one le lam
-- statement:
--   The Ramified Coefficient Chains construction uses the one le lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L124-L132

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.RamifiedCoefficientChains.one_le_lam (l H : ℕ) (hl : 2 ≤ l) : 1 ≤ lam l H := by sorry
