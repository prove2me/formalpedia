-- Prove2me | Theorems.hex_ec.hex_5f.Thm_Formalism_MainNotions_G_Joints_monoL_eq
-- name    : Formalism.MainNotions.G.Joints.monoL_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:31.632774+00:00
-- url     : https://prove2.me/theorems/ec5f868a-7261-5186-b83f-b434bae14e9f
-- title:
--   Joints: mono L eq
-- statement:
--   The Joints construction uses the mono L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L327-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L327-L331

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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.monoL_eq {K : Type*} [Field K] {r : ℕ} (e : Fin r → ℕ) :
    monoL (K := K) e = monomial (atLetter () e) 1 := by sorry
