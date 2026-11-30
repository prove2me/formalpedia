-- Prove2me | Theorems.hex_dc.hex_65.Thm_Formalism_MainNotions_Gaps_T0_localForm_of_weakForm
-- name    : Formalism.MainNotions.Gaps.T0.localForm_of_weakForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:58:59.823134+00:00
-- url     : https://prove2.me/theorems/dc653968-8751-5cbc-8d8e-e7011605fd7b
-- title:
--   T0: local Form of weak Form
-- statement:
--   The T0 construction uses the local Form of weak Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L271-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L271-L277

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.localForm_of_weakForm (h : Thm0LocalW (D := D) (B := B) (P := P) (j := j)) :
    Thm0Local (D := D) (B := B) (P := P) (j := j) := by sorry
