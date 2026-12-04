-- Prove2me | Theorems.hex_df.hex_fe.Thm_GlobalTheory_HWL_MatDecompl_padic_conj
-- name    : GlobalTheory.HWL.MatDecompl.padic_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:09:08.328968+00:00
-- url     : https://prove2.me/theorems/dffed932-f070-5c24-bad6-e7eb91bda6b0
-- title:
--   Mat Decompl: padic conj
-- statement:
--   The Mat Decompl construction uses the padic conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L220-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L220-L315

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}

theorem GlobalTheory.HWL.MatDecompl.padic_conj {φ : R →+* R} {io : E →+* R} {S : Subring R} (hφS : ∀ x ∈ S, φ x ∈ S)
    (hioS : ∀ e, io e ∈ S) (hsat : ∀ x, (p : R) * x ∈ S → x ∈ S)
    (hJ : ∀ x : R, IsUnit (1 + (p : R) * x))
    (sep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (compS : ∀ x : ℕ → R, (∀ i, x i ∈ S) → ∃ y ∈ S, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : R) ^ i * x i = (p : R) ^ k * r)
    (compE : ∀ x : ℕ → E, ∃ y, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : E) ^ i * x i = (p : E) ^ k * r)
    (F : Matrix n n R) (hF : F ∈ matS S) (e : Matrix n n E) (r₀ : Matrix n n R)
    (he : F = io.mapMatrix e + (p : R) • r₀)
    (hL : ∀ y ∈ matS S, ∃ z ∈ matS S, ∃ (d : Matrix n n E) (r : Matrix n n R),
      y + io.mapMatrix e * φ.mapMatrix z - z * io.mapMatrix e = io.mapMatrix d + (p : R) • r) :
    ∃ e', Conj φ S F (io.mapMatrix e') := by sorry
