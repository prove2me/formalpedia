-- Prove2me | Theorems.hex_ee.hex_7d.Thm_GlobalTheory_DedekindZetaBound_hasSum_zeta_pow
-- name    : GlobalTheory.DedekindZetaBound.hasSum_zeta_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:44:17.231073+00:00
-- url     : https://prove2.me/theorems/ee7d8a65-dfaa-5c6c-82ff-cd14f935b8f8
-- title:
--   Dedekind Zeta Bound: has Sum zeta pow
-- statement:
--   The Dedekind Zeta Bound construction uses the has Sum zeta pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L39-L52

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_9d.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeDedekindZetaRealValueAndLeZetaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.DedekindZetaBound

theorem GlobalTheory.DedekindZetaBound.hasSum_zeta_pow {l : ℕ} (hl : 2 ≤ l) (k : ℕ) :
    HasSum (fun n : ℕ => (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n : ℕ) : ℝ) *
      ((n : ℝ) ^ l)⁻¹) ((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) ^ k) := by sorry
