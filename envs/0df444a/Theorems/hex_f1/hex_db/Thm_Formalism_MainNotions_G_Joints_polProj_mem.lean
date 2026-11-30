-- Prove2me | Theorems.hex_f1.hex_db.Thm_Formalism_MainNotions_G_Joints_polProj_mem
-- name    : Formalism.MainNotions.G.Joints.polProj_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:16:02.099482+00:00
-- url     : https://prove2.me/theorems/f1dbb58a-5810-5ed8-860c-eb0f0a4caa35
-- title:
--   Joints: pol Proj mem
-- statement:
--   The Joints construction uses the pol Proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1375-L1382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1375-L1382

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.polProj_mem (d : ι → ℕ) (F : MvPolynomial (ι × Fin r) K) : polProj K d F ∈ Pol K r d := by sorry
