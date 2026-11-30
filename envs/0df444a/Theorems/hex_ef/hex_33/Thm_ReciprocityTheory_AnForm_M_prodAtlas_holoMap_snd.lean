-- Prove2me | Theorems.hex_ef.hex_33.Thm_ReciprocityTheory_AnForm_M_prodAtlas_holoMap_snd
-- name    : ReciprocityTheory.AnForm.M.prodAtlas_holoMap_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:34:40.403734+00:00
-- url     : https://prove2.me/theorems/ef33576b-e9a3-5b8f-bc76-f9e1a78301bd
-- title:
--   M: prod Atlas holo Map snd
-- statement:
--   The M construction uses the prod Atlas holo Map snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/FubiniStudyPotentialProductIsPotential.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/FubiniStudyPotentialProductIsPotential.lean#L105-L107

import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_f4.hex_a4.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HomogeneousLiftHolomorphicOnSnd
import Definitions.hex_a7.hex_3c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_FubiniStudyPotentialProductIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory OnePoint CompatibleChartOperations
noncomputable section

theorem ReciprocityTheory.AnForm.M.prodAtlas_holoMap_snd {e e' : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas e X) (B : FinHolAtlas e' Y) : HoloMap (prodAtlas A B) B Prod.snd := by sorry
