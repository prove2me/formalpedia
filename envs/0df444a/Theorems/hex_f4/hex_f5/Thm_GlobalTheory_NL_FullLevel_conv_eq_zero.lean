-- Prove2me | Theorems.hex_f4.hex_f5.Thm_GlobalTheory_NL_FullLevel_conv_eq_zero
-- name    : GlobalTheory.NL.FullLevel.conv_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:40:44.156113+00:00
-- url     : https://prove2.me/theorems/f4f59420-961c-5112-a0c2-e67ec8faaeb8
-- title:
--   Full Level: conv eq zero
-- statement:
--   The Full Level construction uses the conv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L19-L21

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullLevel
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.FullLevel.conv_eq_zero (e : PowerSeries L) (f : ℤ → M) (w : ℕ) (h0 : ∀ k : ℤ, k < -(w : ℤ) → f k = 0)
    (k : ℤ) (hk : k < -(w : ℤ)) : conv e f k = 0 := by sorry
