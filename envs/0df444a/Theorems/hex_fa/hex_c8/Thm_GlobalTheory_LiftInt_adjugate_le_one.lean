-- Prove2me | Theorems.hex_fa.hex_c8.Thm_GlobalTheory_LiftInt_adjugate_le_one
-- name    : GlobalTheory.LiftInt.adjugate_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:24:38.335637+00:00
-- url     : https://prove2.me/theorems/fac83342-80ad-5903-bf0c-1bd483093f7e
-- title:
--   Lift Int: adjugate le one
-- statement:
--   The Lift Int construction uses the adjugate le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaximalCompactUnitaryOfSplitPlaceLift.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaximalCompactUnitaryOfSplitPlaceLift.lean#L53-L62

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_fc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactUnitaryOfSplitPlaceLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LiftInt
variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem GlobalTheory.LiftInt.adjugate_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, v (A i j) ≤ 1) :
    ∀ i j, v (A.adjugate i j) ≤ 1 := by sorry
