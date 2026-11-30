-- Prove2me | Theorems.hex_fc.hex_8a.Thm_PI_SupportDatumW_prodFac_append
-- name    : PI.SupportDatumW.prodFac_append
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:59.203289+00:00
-- url     : https://prove2.me/theorems/fc8a82ed-2389-5f06-bbf8-ae08a10aa04d
-- title:
--   Support Datum W: prod Fac append
-- statement:
--   The Support Datum W construction uses the prod Fac append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L65-L71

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

theorem PI.SupportDatumW.prodFac_append {A B : Type} [CommMonoid B] (g : ℕ → ℕ → A → B) (l1 l2 : List (A × ℕ)) (a : ℕ) :
    prodFac g a (l1 ++ l2) = prodFac g a l1 * prodFac g (a + (l1.map Prod.snd).sum) l2 := by sorry
