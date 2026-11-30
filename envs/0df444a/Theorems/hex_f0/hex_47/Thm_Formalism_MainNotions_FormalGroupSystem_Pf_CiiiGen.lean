-- Prove2me | Theorems.hex_f0.hex_47.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_CiiiGen
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.CiiiGen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:20:47.597145+00:00
-- url     : https://prove2.me/theorems/f047e84c-2a9d-5fdc-8c2b-75e04cad83e2
-- title:
--   Pf: Ciii Gen
-- statement:
--   The Pf construction uses the Ciii Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L575-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L575-L606

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.CiiiGen (v : X.Pl) (u mh : ℕ → X.G.Kf) (j : ℕ) (hu : ∀ l ∈ Icc 1 (j + 1), X.vEqK (u l) 0)
    (hc : ∀ l ≤ X.G.P.r, X.vGeK (X.cl v mh (j + 1) l) 0)
    (hcr : X.vGeK (X.cl v mh (j + 1) X.G.P.r) (X.alEven v)) (B : ℝ)
    (hB : ∀ i ∈ Icc 1 X.G.P.r, ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Tt v i (j + 1) (X.Kz j G)) B)
    (hA : ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Kz j G) (B - X.alEven v)) :
    ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Zop v u mh (j + 1) (X.Kz j G)) B := by sorry
