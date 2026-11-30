-- Prove2me | Theorems.hex_f7.hex_a4.Thm_PI_SumOrbC
-- name    : PI.SumOrbC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:02:56.715106+00:00
-- url     : https://prove2.me/theorems/f7a48878-67db-5714-a207-aac45c2bc2fc
-- title:
--   PI: Sum Orb C
-- statement:
--   The PI construction uses the Sum Orb C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SumOrbC.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SumOrbC.lean#L5-L6

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9a.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_SizeGe
import Definitions.hex_c7.hex_e1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumOrbC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PI.SumOrbC : ∀ (D : Formalism.BasicNotions.D7) (L : Formalism.BasicNotions.SizeData₂ D) (X : Formalism.MainNotions.G.Inst D L) (K : Formalism.MainNotions.G.Consts) (ce : Formalism.BasicNotions.ErrC) (E : Formalism.MainNotions.OrbitPlaces.Ent D) (C6 C : ℝ), Formalism.MainNotions.OrbitPlaces.Shape D L X E → Formalism.MainNotions.OrbitPlaces.CLarge C6 C K ce → Formalism.MainNotions.OrbitPlaces.ValuationSumBound E L ce C := by sorry
