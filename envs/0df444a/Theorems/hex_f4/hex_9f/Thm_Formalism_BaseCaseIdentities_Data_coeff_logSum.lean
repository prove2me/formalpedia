-- Prove2me | Theorems.hex_f4.hex_9f.Thm_Formalism_BaseCaseIdentities_Data_coeff_logSum
-- name    : Formalism.BaseCaseIdentities.Data.coeff_logSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:57:21.772288+00:00
-- url     : https://prove2.me/theorems/f49f37e5-6dc3-49ad-bf9a-ac457d4c9b68
-- title:
--   Data: coeff log Sum
-- statement:
--   The Data construction uses the coeff log Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/FixAll.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/FixAll.lean#L89-L95

import Definitions.hex_86.hex_bb.Def_Formalism_FrobeniusBaseCase_StatementFix
import Definitions.hex_93.hex_5a.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_BaseCaseFalseGeneralHolds
import Definitions.hex_5e.hex_d7.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_FixAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open Formalism Formalism.BaseCaseIdentities
noncomputable section
open Classical
open Formalism.BaseCaseIdentities.Data
variable {k : Type*} [Field k] {Z C : Type*} [Fintype Z] [Fintype C] (D : Data k Z C)

theorem Formalism.BaseCaseIdentities.Data.coeff_logSum (t : C → MvPowerSeries Z k) (b : C) (A : Z →₀ ℕ) (N : ℕ) :
    coeff A (∑ c, ∑ j ∈ Finset.Icc 1 N, MvPowerSeries.C (D.al c j b) * t c ^ (D.l ^ j)) =
      ∑ c, ∑ j ∈ Finset.Icc 1 N, D.al c j b * coeff A (t c ^ (D.l ^ j)) := by sorry
