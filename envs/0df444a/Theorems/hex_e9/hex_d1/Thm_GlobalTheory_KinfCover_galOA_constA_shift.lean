-- Prove2me | Theorems.hex_e9.hex_d1.Thm_GlobalTheory_KinfCover_galOA_constA_shift
-- name    : GlobalTheory.KinfCover.galOA_constA_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:00.102055+00:00
-- url     : https://prove2.me/theorems/e9d1b19d-2729-52ba-accd-be832c81465f
-- title:
--   Kinf Cover: gal OA const A shift
-- statement:
--   The Kinf Cover construction uses the gal OA const A shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs.lean#L48-L61

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_79.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KinfCover
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a]
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)

theorem GlobalTheory.KinfCover.galOA_constA_shift {g : GQ l} {m : ℕ}
    (hm : ∀ w : Wq l a, Per.σA g (wA l a w) = wA l a ((sigma l a ^ m) w)) (x : ZMod a → O) :
    galOA O g (constA t x) = constA t fun τ => x (τ - m) := by sorry
