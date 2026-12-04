-- Prove2me | Theorems.hex_f0.hex_60.Thm_GlobalTheory_SiegelSet_Model_rank_zero
-- name    : GlobalTheory.SiegelSet.Model.rank_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:06.039482+00:00
-- url     : https://prove2.me/theorems/f06006ed-546e-555e-b74d-c183e066ffa0
-- title:
--   Model: rank zero
-- statement:
--   The Model construction uses the rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L130-L135

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.SiegelSet.Model.rank_zero {J : Matrix (Fin 0) (Fin 0) E} {X Y : Matrix (Fin 0) (Fin r) E} (hW : IsWittFrame σ J X Y) :
    r = 0 ∧ IsCompact ({1} : Set (GAd σ J)) ∧ ∀ g, ∃ γ ∈ ratPts σ J, ∃ s ∈ ({1} : Set (GAd σ J)), g = γ * s := by sorry
