-- Prove2me | Theorems.hex_fb.hex_6c.Thm_GlobalTheory_ApproxIdem_improve
-- name    : GlobalTheory.ApproxIdem.improve
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:23:13.92113+00:00
-- url     : https://prove2.me/theorems/fb6c8d17-5f2c-564e-92f3-885b18616a1c
-- title:
--   Approx Idem: improve
-- statement:
--   The Approx Idem construction uses the improve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceOne.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceOne.lean#L11-L26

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

theorem GlobalTheory.ApproxIdem.improve {O F : Type*} [CommRing O] [NormedField F] (f g : O →+* F) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hg : ∀ a, ‖g a‖ ≤ 1) (r : ℝ) (e : O) (h1 : ‖f e - 1‖ ≤ r) (h2 : ‖g e‖ ≤ r) (m : ℕ) :
    ∃ ε : O, ‖f ε - 1‖ ≤ r ^ m ∧ ‖g ε‖ ≤ r ^ m := by sorry
