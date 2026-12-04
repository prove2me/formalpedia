-- Prove2me | Theorems.hex_e3.hex_6b.Thm_GlobalTheory_WH_pullY_mem_Z
-- name    : GlobalTheory.WH.pullY_mem_Z
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:48.66357+00:00
-- url     : https://prove2.me/theorems/e36b7203-ed77-58f9-beb5-6aa241dc95bb
-- title:
--   WH: pull Y mem Z
-- statement:
--   The WH construction uses the pull Y mem Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L301-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L301-L309

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory.WH.PullCoc

theorem GlobalTheory.WH.pullY_mem_Z : ∀ (d a : ℕ) (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K] [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K'] (x : Fin (d + 1) → F) (j2 : K →ₐ[ℂ] K'), IsFinCover ℂ K x → IsFinCover ℂ K' x → ∀ {κ : Type} [LinearOrder κ] [Fintype κ] (p1 p2 : κ → Fin (d + 1)) (z : κ → K ⊗[ℂ] K), IsGen F K x p1 p2 z → ∀ (n : ℤ), ∀ c ∈ (totZ F K x p1 p2 a z).Z n, pullY j2 c ∈ (totY x p1 p2 j2 z).Z n := by sorry
