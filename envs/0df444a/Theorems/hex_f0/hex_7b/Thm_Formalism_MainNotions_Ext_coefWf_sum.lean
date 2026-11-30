-- Prove2me | Theorems.hex_f0.hex_7b.Thm_Formalism_MainNotions_Ext_coefWf_sum
-- name    : Formalism.MainNotions.Ext.coefWf_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:07:09.045921+00:00
-- url     : https://prove2.me/theorems/f07b52bc-be45-4f72-8b29-58227f128dbe
-- title:
--   Ext: coef Wf sum
-- statement:
--   The Ext construction uses the coef Wf sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/CoefWfZero.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/CoefWfZero.lean#L16-L18

import Definitions.hex_5c.hex_d2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfPhAt
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.MainNotions.Ext.coefWf_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ ℂ_[p]) (h : ∀ i ∈ s, CoefWf (f i)) :
    CoefWf (∑ i ∈ s, f i) := by sorry
