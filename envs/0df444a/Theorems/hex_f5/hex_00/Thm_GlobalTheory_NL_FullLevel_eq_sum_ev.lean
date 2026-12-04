-- Prove2me | Theorems.hex_f5.hex_00.Thm_GlobalTheory_NL_FullLevel_eq_sum_ev
-- name    : GlobalTheory.NL.FullLevel.eq_sum_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:39:48.730482+00:00
-- url     : https://prove2.me/theorems/f500eb0c-949e-56c7-b8ab-e01934400c99
-- title:
--   Full Level: eq sum ev
-- statement:
--   The Full Level construction uses the eq sum ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L99-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L99-L122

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

theorem GlobalTheory.NL.FullLevel.eq_sum_ev {L R : Type} [Field L] [CommRing R] (Fil : ℤ → AddSubgroup R) (hanti : Antitone Fil)
    (hmul : ∀ a b x y, x ∈ Fil a → y ∈ Fil b → x * y ∈ Fil (a + b)) (hexh : ∀ x, ∃ a, x ∈ Fil a)
    (hsep : ∀ x, (∀ a, x ∈ Fil a) → x = 0) (ι : L → R) (t : R) (ev : PowerSeries L → R)
    (hev : ∀ (f : PowerSeries L) (M : ℕ),
      ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * t ^ k ∈ Fil (M : ℤ))
    {r : ℕ} (P : Fin r → R) (g : Fin r → PowerSeries L) (y : R) (c : ℤ)
    (hy : ∀ M : ℕ, y - ∑ k ∈ Finset.range M, t ^ k * ∑ a, ι (PowerSeries.coeff k (g a)) * P a ∈
      Fil ((M : ℤ) - c)) : y = ∑ a, ev (g a) * P a := by sorry
