-- Prove2me | Theorems.hex_e9.hex_85.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_symmetric_finite
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_symmetric_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:43:50.010433+00:00
-- url     : https://prove2.me/theorems/e985ddc4-dbf0-51d2-b38e-adef178bbd4c
-- title:
--   Symmetric Form Blocks: closed of symmetric finite
-- statement:
--   The Symmetric Form Blocks construction uses the closed of symmetric finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryFinitenessWindowLevelDimOnAdmissible.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryFinitenessWindowLevelDimOnAdmissible.lean#L29-L30

import Definitions.hex_95.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthogonalityWindow
import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_8b.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryFinitenessWindowLevelDimOnAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_symmetric_finite (D : Formalism.BasicNotions.D7) (hY : RestYbc) (hO : OrthLat) (h : SymmetryFinitenessWindowLevelDimOnAdmissible D) : IntegralityFromMetricForLargeConstants D := by sorry
