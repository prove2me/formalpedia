-- Prove2me | Theorems.hex_e9.hex_2c.Thm_GlobalTheory_JSW_MirCinf_secMatInf_mem_lev
-- name    : GlobalTheory.JSW.MirCinf.secMatInf_mem_lev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:10:44.288296+00:00
-- url     : https://prove2.me/theorems/e92c98b2-c399-5669-b0d7-77d72ef28cb9
-- title:
--   Mir Cinf: sec Mat Inf mem lev
-- statement:
--   The Mir Cinf construction uses the sec Mat Inf mem lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L30-L39

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd
import Definitions.hex_42.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionMatrixInvertibleLevelReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.secMatInf_mem_lev (ρ : Fin n) (j : InfinitePlace E → Fin n) (hj : ∀ w, j w ≤ ρ) (v : Fin n → Cinf E)
    (hv : ∀ w, v (j w) w ≠ 0) : toGLInf (Matrix.of (secMatInf ρ j v)) ∈ levSetInf E n (ρ + 1) := by sorry
