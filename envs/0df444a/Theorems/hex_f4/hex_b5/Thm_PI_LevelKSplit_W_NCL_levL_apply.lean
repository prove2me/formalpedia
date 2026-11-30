-- Prove2me | Theorems.hex_f4.hex_b5.Thm_PI_LevelKSplit_W_NCL_levL_apply
-- name    : PI.LevelKSplit.W.NCL.levL_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:26:43.319175+00:00
-- url     : https://prove2.me/theorems/f4b598a6-2761-4c44-a0f3-978ad71a8162
-- title:
--   NCL: lev L apply
-- statement:
--   The NCL construction uses the lev L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelSplitting/LevLSubPerp.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelSplitting/LevLSubPerp.lean#L66-L70

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_d0.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevLSubPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCL
open PI.VolSemiDirect.W.PG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

theorem PI.LevelKSplit.W.NCL.levL_apply (D : Dat A n r) (U W : Matrix (Fin r) (Fin r) A) (x : n → A) :
    levL D U W x = pV D x + ∑ a, (∑ b, U a b * D.h (D.f b) x) • D.e a +
      ∑ d, (∑ b, W d b * D.h (D.e b) x) • D.f d := by sorry
