-- Prove2me | Theorems.hex_f6.hex_61.Thm_LateralTheory_E_LeafNormalModelPf_shift_mem
-- name    : LateralTheory.E.LeafNormalModelPf.shift_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:44.553412+00:00
-- url     : https://prove2.me/theorems/f6613ef1-ba42-5d0d-acb3-cdda33e363fc
-- title:
--   Leaf Normal Model Pf: shift mem
-- statement:
--   The Leaf Normal Model Pf construction uses the shift mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L99-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L99-L124

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafNormalModelPf

theorem LateralTheory.E.LeafNormalModelPf.shift_mem {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {u : L} (hu : u ≠ 0) (c : L)
    (hc : c ∈ Algebra.adjoin Ω {u}) : ∃ N : ℕ, ∀ m, N ≤ m → c * u⁻¹ ^ m ∈ Algebra.adjoin Ω {u⁻¹} := by sorry
