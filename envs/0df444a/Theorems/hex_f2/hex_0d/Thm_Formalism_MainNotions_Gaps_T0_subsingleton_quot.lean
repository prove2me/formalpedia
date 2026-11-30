-- Prove2me | Theorems.hex_f2.hex_0d.Thm_Formalism_MainNotions_Gaps_T0_subsingleton_quot
-- name    : Formalism.MainNotions.Gaps.T0.subsingleton_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:52.033127+00:00
-- url     : https://prove2.me/theorems/f20dc1c3-f4cd-5803-986c-960716793c8a
-- title:
--   T0: subsingleton quot
-- statement:
--   The T0 construction uses the subsingleton quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L84-L89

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

theorem Formalism.MainNotions.Gaps.T0.subsingleton_quot {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Subsingleton M]
    (N : Submodule R M) : Subsingleton (M ⧸ N) := by sorry
