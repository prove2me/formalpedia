-- Prove2me | Theorems.hex_f5.hex_22.Thm_GlobalTheory_ApproxIdem_dichotomy
-- name    : GlobalTheory.ApproxIdem.dichotomy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:56.082047+00:00
-- url     : https://prove2.me/theorems/f522dffd-b3a9-524c-9d71-6ca7e52690a4
-- title:
--   Approx Idem: dichotomy
-- statement:
--   The Approx Idem construction uses the dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceOne.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceOne.lean#L28-L58

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield GlobalTheory.PlaceComponents
open GlobalTheory GlobalTheory.ApproxIdem

theorem GlobalTheory.ApproxIdem.dichotomy {p : ℕ} [Fact p.Prime] (a b : ℂ_[p]) (k n : ℤ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hs : a + b = 1 + p * k) (hp : a * b = p * n) :
    (‖a - 1‖ ≤ (p : ℝ)⁻¹ ∧ ‖b‖ ≤ (p : ℝ)⁻¹) ∨ (‖b - 1‖ ≤ (p : ℝ)⁻¹ ∧ ‖a‖ ≤ (p : ℝ)⁻¹) := by sorry
