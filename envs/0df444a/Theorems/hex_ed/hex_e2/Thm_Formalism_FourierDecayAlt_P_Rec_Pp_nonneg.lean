-- Prove2me | Theorems.hex_ed.hex_e2.Thm_Formalism_FourierDecayAlt_P_Rec_Pp_nonneg
-- name    : Formalism.FourierDecayAlt.P.Rec.Pp_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:00:06.494728+00:00
-- url     : https://prove2.me/theorems/ede296a3-6d1a-46fe-8b86-1a5646222942
-- title:
--   Rec: Pp nonneg
-- statement:
--   The Rec construction uses the Pp nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SharpRecursion.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SharpRecursion.lean#L53-L54

import Definitions.hex_54.hex_4d.Def_Formalism_HermitianCurvature_Statement
import Mathlib
import Definitions.hex_b1.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SharpRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Rec
open Finset Real

theorem Formalism.FourierDecayAlt.P.Rec.Pp_nonneg {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (i : ℕ) : 0 ≤ Pp e i := by sorry
