-- Prove2me | Theorems.hex_dc.hex_c8.Thm_Formalism_MainNotions_ShortIntervalPrimes_log_X_lower_of_corollary_five_six
-- name    : Formalism.MainNotions.ShortIntervalPrimes.log_X_lower_of_corollary_five_six
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:48:23.655015+00:00
-- url     : https://prove2.me/theorems/dcc86fdf-4288-5e15-b9e1-6f2dc14ab3ce
-- title:
--   Short Interval Primes: log X lower of corollary five six
-- statement:
--   The Short Interval Primes construction uses the log X lower of corollary five six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L486-L520
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L486-L520

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ShortIntervalPrimes.log_X_lower_of_corollary_five_six {eps : ℝ} (Fm : FamP eps) (h : StandardLattice.FamilyVandermondeCountExplicit Fm) : ShortIntervalPrimes.proportionalityInputFamily Fm := by sorry
