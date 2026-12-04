-- Prove2me | Theorems.hex_fb.hex_af.Thm_GlobalTheory_FrobDescent_near_zero_of
-- name    : GlobalTheory.FrobDescent.near_zero_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:53:16.308134+00:00
-- url     : https://prove2.me/theorems/fbaf8a10-0ca4-5212-817d-30c68ee82e94
-- title:
--   Frob Descent: near zero of
-- statement:
--   The Frob Descent construction uses the near zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L341-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L341-L347

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.TorsionBoundCompare PowerSeries
variable {O E A R : Type} [CommRing O] [CommRing E] [CommRing A] [CommRing R] {n p : ℕ}
variable {ι : A →+* R} {t : R} {σ : LetA O n →+* R}
variable {a : LetA O n →+* E} {io : E →+* R}

theorem GlobalTheory.FrobDescent.near_zero_of {σ₀ : LetA O n → A} (hσ₀ : ∀ f, io (a f) = ι (σ₀ f)) (ht : io (a letπ) = t)
    (hd : ∀ e : E, ∃ f k e', e * a (letπ ^ k) - a f = (p : E) * e') (e : E) :
    ∃ k, Near ι p t 0 (t ^ k * io e) := by sorry
