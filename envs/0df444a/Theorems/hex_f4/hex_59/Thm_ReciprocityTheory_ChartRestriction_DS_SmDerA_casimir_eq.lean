-- Prove2me | Theorems.hex_f4.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_casimir_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.SmDerA.casimir_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:18:40.951162+00:00
-- url     : https://prove2.me/theorems/f459a13a-c023-5803-8db3-d6986f0e50e2
-- title:
--   Sm Der A: casimir eq
-- statement:
--   The Sm Der A construction uses the casimir eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L452-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L452-L472

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M)

theorem ReciprocityTheory.ChartRestriction.DS.SmDerA.casimir_eq (ε : Fin n → Bool) :
    casimir E = -∑ p : Fin n × Fin n, (casWt p * casSg ε p) • (actM E (casGen ε p) * actM E (casGen ε p)) := by sorry
