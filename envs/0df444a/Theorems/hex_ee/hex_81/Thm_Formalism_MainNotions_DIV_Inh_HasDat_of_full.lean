-- Prove2me | Theorems.hex_ee.hex_81.Thm_Formalism_MainNotions_DIV_Inh_HasDat_of_full
-- name    : Formalism.MainNotions.DIV.Inh.HasDat_of_full
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:24:12.985548+00:00
-- url     : https://prove2.me/theorems/ee816720-3832-57fc-bdee-30170542b6dd
-- title:
--   Inh: Has Dat of full
-- statement:
--   The Inh construction uses the Has Dat of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L123-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L123-L135

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.HasDat_of_full {D : D7} (P : ModuliIntegralCharts.Prov D)
    (hP : ∀ r j, 1 ≤ j → j + 1 ≤ r → ∃ w : P.Dat, P.rk w = r ∧ P.jj w = j) (j : ℕ) (h1 : 1 ≤ j) : HasDat P j := by sorry
