-- Prove2me | Theorems.hex_f3.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_coarseA_ge
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nb_coarseA_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:00:35.879766+00:00
-- url     : https://prove2.me/theorems/f3fe51d8-d652-5540-9ded-f4d3c0b3e534
-- title:
--   Pf: nb coarse A ge
-- statement:
--   The Pf construction uses the nb coarse A ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/BlockYZeroLeOfBound.lean#L145-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/BlockYZeroLeOfBound.lean#L145-L161

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_BlockYZeroLeOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ) (jp : ℕ)
  (du : Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X)

theorem Formalism.MainNotions.ColumnSystems.Pf.nb_coarseA_ge (hp : 0 < X.p) (b : SegBlock (segS X.TT j) X.m) (i : Fin (segS X.TT j)) :
    coarseA X.p (X.seg C0 CE1 CE2 j) b i ≤
      coarseA X.p (X.seg C0 CE1 CE2 j) (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) i + (X.m + 1) := by sorry
