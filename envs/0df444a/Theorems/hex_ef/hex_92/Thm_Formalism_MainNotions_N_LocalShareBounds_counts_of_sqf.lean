-- Prove2me | Theorems.hex_ef.hex_92.Thm_Formalism_MainNotions_N_LocalShareBounds_counts_of_sqf
-- name    : Formalism.MainNotions.N.LocalShareBounds.counts_of_sqf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:50.158139+00:00
-- url     : https://prove2.me/theorems/ef92535f-84a2-5a18-84e2-d25bca71b5ee
-- title:
--   Local Share Bounds: counts of sqf
-- statement:
--   The Local Share Bounds construction uses the counts of sqf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/SqfCounts.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/SqfCounts.lean#L18-L41

import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_22.hex_d5.Def_Formalism_PeriodIntegrals_SqfRootsInj
import Definitions.hex_0c.hex_3c.Def_Formalism_PeriodIntegrals_SqfRootShift
import Definitions.hex_19.hex_57.Def_Formalism_PeriodIntegrals_SqfDivDeg
import Definitions.hex_fb.hex_90.Def_Formalism_PeriodIntegrals_SqfPrimeFactor
import Definitions.hex_18.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootsInj
import Definitions.hex_15.hex_ad.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootShift
import Definitions.hex_02.hex_12.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfDivDeg
import Definitions.hex_38.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimesDyadicRS
import Definitions.hex_3b.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreePrimeFactor_SqfPrimeFactorOf
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial

theorem Formalism.MainNotions.N.LocalShareBounds.counts_of_sqf (h3 : PI.SqfRootsInj.Claim) (h4 : PI.SqfRootShift.Claim)
    (h5 : PI.SqfDivDeg.Claim) (h6 : PI.SqfPrimeFactor.Claim) (D : D7) : Counts D := by sorry
