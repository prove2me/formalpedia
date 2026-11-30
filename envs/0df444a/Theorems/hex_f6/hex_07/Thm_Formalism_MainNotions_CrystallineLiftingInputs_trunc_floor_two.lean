-- Prove2me | Theorems.hex_f6.hex_07.Thm_Formalism_MainNotions_CrystallineLiftingInputs_trunc_floor_two
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.trunc_floor_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:50:50.5192+00:00
-- url     : https://prove2.me/theorems/f6072bfe-62ba-5d65-9d6c-61f037e46517
-- title:
--   Crystalline Lifting Inputs: trunc floor two
-- statement:
--   The Crystalline Lifting Inputs construction uses the trunc floor two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L500-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L500-L509

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.CrystallineLiftingInputs.trunc_floor_two (O : Type) [CommRing O] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l)
    (ε u' w : PowerSeries O) (X y : ℕ) :
    PowerSeries.C ((l : O) ^ ⌊(X : ℝ) / ((l : ℝ) - 1) ^ 2 + 1⌋₊) *
        (w * (PowerSeries.X - PowerSeries.C (l : O)) * PowerSeries.X ^ (l - 1) *
          (PowerSeries.C (l : O) * ε + u' * PowerSeries.X ^ l) ^ (l - 1)) ^ y ∈
      Ideal.span {PowerSeries.C ((l : O) ^ eY l y),
        (PowerSeries.X - PowerSeries.C (l : O)) * PowerSeries.X ^ X} := by sorry
