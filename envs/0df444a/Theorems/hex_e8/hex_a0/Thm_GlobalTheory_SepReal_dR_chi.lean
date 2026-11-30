-- Prove2me | Theorems.hex_e8.hex_a0.Thm_GlobalTheory_SepReal_dR_chi
-- name    : GlobalTheory.SepReal.dR_chi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:50:44.708208+00:00
-- url     : https://prove2.me/theorems/e8a017ed-0d10-5e47-a98b-6759160ad9b2
-- title:
--   Sep Real: d R chi
-- statement:
--   The Sep Real construction uses the d R chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L189-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L189-L199

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
attribute [instance] TensDat.nK TensDat.iK
open scoped ContDiff
open GlobalTheory.Survey.MatrixExponentialEntries (chi)

theorem GlobalTheory.SepReal.dR_chi (m : ℤ) (X : Mat 1) (w : ℂ) : dR (chi m) X w = m * X 0 0 * w := by sorry
