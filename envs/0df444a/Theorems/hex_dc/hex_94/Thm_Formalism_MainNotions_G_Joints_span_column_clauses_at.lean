-- Prove2me | Theorems.hex_dc.hex_94.Thm_Formalism_MainNotions_G_Joints_span_column_clauses_at
-- name    : Formalism.MainNotions.G.Joints.span_column_clauses_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:45:56.66119+00:00
-- url     : https://prove2.me/theorems/dc9460fc-055b-503a-a314-999b9214e045
-- title:
--   Joints: span column clauses at
-- statement:
--   The Joints construction uses the span column clauses at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L822-L825
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L822-L825

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.span_column_clauses_at (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Formalism.MainNotions.PlaneGramData.ColumnDegreeBoundAtRing O := by sorry
