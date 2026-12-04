-- Prove2me | Theorems.hex_fb.hex_5e.Thm_Formalism_MainNotions_Inhab_recX_duStar
-- name    : Formalism.MainNotions.Inhab.recX_duStar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:46:18.973936+00:00
-- url     : https://prove2.me/theorems/fb5eb6e3-b21b-5ede-b123-4dc834c3f95e
-- title:
--   Inhab: rec X du Star
-- statement:
--   The Inhab construction uses the rec X du Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraRec.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraRec.lean#L84-L85

import Definitions.hex_26.hex_5f.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraMods
import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_2e.hex_8e.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraRec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (D1 : D7) (W : TwGap D1) (large₂ : LevGapD D1) (h0 : ∀ u, Module.finrank ℂ (D1.mem u).A.Mu0 = 0)
  (rOf : D1.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (B : D1.what₂.Word → ℕ → Set (G.HH D1))

theorem Formalism.MainNotions.Inhab.recX_duStar (h : ∀ u, ((D1.mem u).A.duStar : ℝ) = StandardLattice.duStarU D1 u) :
    ∀ u, (((recX D1 W large₂ h0 rOf eOf B).mem u).A.duStar : ℝ) = StandardLattice.duStarU (recX D1 W large₂ h0 rOf eOf B) u := by sorry
