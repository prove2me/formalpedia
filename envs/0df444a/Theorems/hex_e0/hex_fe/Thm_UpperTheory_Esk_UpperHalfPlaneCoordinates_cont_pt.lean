-- Prove2me | Theorems.hex_e0.hex_fe.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont_pt
-- name    : UpperTheory.Esk.UpperHalfPlaneCoordinates.cont_pt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:53.423423+00:00
-- url     : https://prove2.me/theorems/e0feaa55-bb2e-4a45-971f-7bcc6cba8694
-- title:
--   Upper Half Plane Coordinates: cont pt
-- statement:
--   The Upper Half Plane Coordinates construction uses the cont pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UpperHalfPlaneCoordinatesProof.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UpperHalfPlaneCoordinatesProof.lean#L62-L64

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates

theorem UpperTheory.Esk.UpperHalfPlaneCoordinates.cont_pt : Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => pt p.1 p.2.1 p.2.2) := by sorry
