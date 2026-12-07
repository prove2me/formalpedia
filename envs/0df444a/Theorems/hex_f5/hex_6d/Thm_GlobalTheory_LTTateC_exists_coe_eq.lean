-- Prove2me | Theorems.hex_f5.hex_6d.Thm_GlobalTheory_LTTateC_exists_coe_eq
-- name    : GlobalTheory.LTTateC.exists_coe_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:44.272641+00:00
-- url     : https://prove2.me/theorems/f56dabe5-df3e-5059-8ac4-9ecfb50b2e52
-- title:
--   LTTate C: exists coe eq
-- statement:
--   The LTTate C construction uses the exists coe eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L167-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L167-L211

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup GlobalTheory.LTTilt
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTateC.exists_coe_eq (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) {F : PowerSeries ↥(OL K)}
    (hF : IsLubinTateSeries π F) {v : ℕ → OC l}
    (hS : ∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i F) * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l]))
    (h0 : v 0 = 0) (n : ℕ) : ∃ z : Om l, (z : ℂ_[l]) = v n := by sorry
