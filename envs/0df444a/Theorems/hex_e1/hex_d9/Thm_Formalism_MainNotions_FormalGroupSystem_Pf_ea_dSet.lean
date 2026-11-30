-- Prove2me | Theorems.hex_e1.hex_d9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_dSet
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_dSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:26.401309+00:00
-- url     : https://prove2.me/theorems/e1d95366-fcea-5c50-a4b3-a7e4f29376d2
-- title:
--   Pf: ea d Set
-- statement:
--   The Pf construction uses the ea d Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L146-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L146-L154

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_dSet (s : Fin n') : Formalism.InvariantFactorPaths.G7.dSet (ea_tT hn TT) (ea_eS hn s) = dSet TT s := by sorry
