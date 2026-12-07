-- Prove2me | Theorems.hex_ea.hex_4f.Thm_GlobalTheory_LTTateC_summable_norm_term
-- name    : GlobalTheory.LTTateC.summable_norm_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:16.903077+00:00
-- url     : https://prove2.me/theorems/ea4fcb56-a83a-5a6d-ac41-e454781e430c
-- title:
--   LTTate C: summable norm term
-- statement:
--   The LTTate C construction uses the summable norm term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L19-L24

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTateC.summable_norm_term {R : Type} [CommRing R] (φ : R →+* ℂ_[l]) (hφ : ∀ r, ‖φ r‖ ≤ 1) {y : ℂ_[l]}
    (hy : ‖y‖ < 1) (G : PowerSeries R) : Summable fun i => ‖φ (PowerSeries.coeff i G) * y ^ i‖ := by sorry
