-- Prove2me | Theorems.hex_f4.hex_70.Thm_GroundTheory_Global_integrable_infiniteZetaBound
-- name    : GroundTheory.Global.integrable_infiniteZetaBound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:53:14.180087+00:00
-- url     : https://prove2.me/theorems/f47010b9-cce3-55ae-b241-aec465fc9447
-- title:
--   Global: integrable infinite Zeta Bound
-- statement:
--   The Global construction uses the integrable infinite Zeta Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L126-L132

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.integrable_infiniteZetaBound {σ : ℝ} (hσ : 1 ≤ σ) {k : ℕ} (hk : 2 * σ + 2 < k) :
    Integrable (infiniteZetaBound (K := K) σ k) (infiniteIdeleMeasure K) := by sorry
