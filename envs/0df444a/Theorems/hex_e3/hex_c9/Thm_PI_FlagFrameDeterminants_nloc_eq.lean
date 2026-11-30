-- Prove2me | Theorems.hex_e3.hex_c9.Thm_PI_FlagFrameDeterminants_nloc_eq
-- name    : PI.FlagFrameDeterminants.nloc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:44.071218+00:00
-- url     : https://prove2.me/theorems/e3c978da-64eb-58f2-9a4f-275574ef01ac
-- title:
--   Flag Frame Determinants: nloc eq
-- statement:
--   The Flag Frame Determinants construction uses the nloc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameA.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameA.lean#L53-L65

import Mathlib
import Definitions.hex_b8.hex_97.Def_Formalism_PeriodIntegrals_TripleFrameDeterminant
import Definitions.hex_7d.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalDet
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}

theorem PI.FlagFrameDeterminants.nloc_eq (dd : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (hdd : dd ≠ 0) {r j : ℕ} (hj : j ≤ r) (x : E) :
    ((Nloc dd r j x : ℚ) : ℝ) = |((Algebra.norm ℚ x : ℚ) : ℝ)| *
      ∏ a : Fin j, ((FractionalIdeal.absNorm (dd ^ (-((r : ℤ) - (a : ℕ)))) : ℚ) : ℝ) ^ 2 := by sorry
