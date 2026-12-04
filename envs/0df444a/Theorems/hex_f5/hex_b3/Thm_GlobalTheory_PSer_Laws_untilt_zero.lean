-- Prove2me | Theorems.hex_f5.hex_b3.Thm_GlobalTheory_PSer_Laws_untilt_zero
-- name    : GlobalTheory.PSer.Laws.untilt_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:27:37.296194+00:00
-- url     : https://prove2.me/theorems/f5b3861a-6847-535d-8c9b-1fbe1ed0f974
-- title:
--   Laws: untilt zero
-- statement:
--   The Laws construction uses the untilt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltToComplexPAdicBasicLaws.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltToComplexPAdicBasicLaws.lean#L12-L13

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.Laws
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.PSer.Laws.untilt_zero : (0 : Fl l).untilt = 0 := by sorry
