-- Prove2me | Theorems.hex_fd.hex_34.Thm_Formalism_MainNotions_Proposition5Numerics_proposition5_at_of_three_parts
-- name    : Formalism.MainNotions.Proposition5Numerics.proposition5_at_of_three_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:09:54.906074+00:00
-- url     : https://prove2.me/theorems/fd34db10-000b-50e3-a209-67b5b0103f40
-- title:
--   Proposition5 Numerics: proposition5 at of three parts
-- statement:
--   The Proposition5 Numerics construction uses the proposition5 at of three parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L125-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L125-L174

import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem Formalism.MainNotions.Proposition5Numerics.proposition5_at_of_three_parts (C CDn CDm CLa : ℝ) (h0n : 0 ≤ CDn) (h0m : 0 ≤ CDm) (hC : CDn + 3 * CDm ≤ 8 * C)
    (hP : PickStep C CDn CLa) (hM : MembStep C CLa) (hN : NumStep C CDm CLa) :
    Proposition5At C (CDn + 2 * CDm + 1) CLa 26 2 24 60 := by sorry
