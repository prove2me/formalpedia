-- Prove2me | Theorems.hex_fc.hex_b1.Thm_GlobalTheory_RamShift_shift_last
-- name    : GlobalTheory.RamShift.shift_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:47:56.750757+00:00
-- url     : https://prove2.me/theorems/fcb1c615-c71d-5a19-923f-ef45dbe02ac2
-- title:
--   Ram Shift: shift last
-- statement:
--   The Ram Shift construction uses the shift last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CondExpEqZeroOfNotMem.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CondExpEqZeroOfNotMem.lean#L74-L81

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_a4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiLocConductorEventually
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipMulMemCell
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open GlobalTheory GlobalTheory.RamShift
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.RamShift.shift_last (m : ℕ) (T : Finset (HeightOneSpectrum (𝓞 E)))
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), (w.adicCompletion E)ˣ) (w : HeightOneSpectrum (𝓞 E)) :
    (shift m T ϖ).1 w (Fin.last m) = 0 := by sorry
