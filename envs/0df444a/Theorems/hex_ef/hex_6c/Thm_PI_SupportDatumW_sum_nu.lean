-- Prove2me | Theorems.hex_ef.hex_6c.Thm_PI_SupportDatumW_sum_nu
-- name    : PI.SupportDatumW.sum_nu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:03.93213+00:00
-- url     : https://prove2.me/theorems/ef6c2490-c69a-5985-b067-25e2aad90f40
-- title:
--   Support Datum W: sum nu
-- statement:
--   The Support Datum W construction uses the sum nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L82-L96

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_30.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_PowModTwoOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SupportDatumW.sum_nu (r a s : ℕ) (ha : 1 ≤ a) (hs : a + s ≤ r + 2) :
    ∑ k ∈ Finset.range s, nu r (a + k) (a + k + 1 - 1) = nu r a (a + s - 1) * s := by sorry
