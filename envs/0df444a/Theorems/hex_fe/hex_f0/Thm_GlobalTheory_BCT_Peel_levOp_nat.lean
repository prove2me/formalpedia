-- Prove2me | Theorems.hex_fe.hex_f0.Thm_GlobalTheory_BCT_Peel_levOp_nat
-- name    : GlobalTheory.BCT.Peel.levOp_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:40.016649+00:00
-- url     : https://prove2.me/theorems/fef0836e-22cb-5c9d-bf28-b95eac199f4f
-- title:
--   Peel: lev Op nat
-- statement:
--   The Peel construction uses the lev Op nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L207-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L207-L213

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.BCT.Peel.levOp_nat {X : Type} [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ H W) (τ : Representation ℂ H X)
    (s : W →ₗ[ℂ] X) (hs : ∀ h w, s (σ h w) = τ h (s w)) (K₀ K : Subgroup H) (a : H → ℂ)
    (ha : {q : H ⧸ K | a q.out ≠ 0}.Finite) (w : W) :
    levOp τ K₀ K a LinearMap.id (s w) = s (levOp σ K₀ K a LinearMap.id w) := by sorry
