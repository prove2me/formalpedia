-- Prove2me | Theorems.hex_f1.hex_e0.Thm_Formalism_MainNotions_G_Joints_isoPol_monomial_weight
-- name    : Formalism.MainNotions.G.Joints.isoPol_monomial_weight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:20.659458+00:00
-- url     : https://prove2.me/theorems/f1e0f40b-7fbc-5d3d-b918-b10ca6faf443
-- title:
--   Joints: iso Pol monomial weight
-- statement:
--   The Joints construction uses the iso Pol monomial weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2291-L2303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2291-L2303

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}

theorem Formalism.MainNotions.G.Joints.isoPol_monomial_weight (LL : Letters ι) (S : Set ι) (m : ι × Fin r →₀ ℕ) (c : K) :
    (monomial m c : MvPolynomial (ι × Fin r) K) ∈ weightSp (glOps K r LL S) (wtS LL S m) := by sorry
