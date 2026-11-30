-- Prove2me | Theorems.hex_fe.hex_a8.Thm_GlobalTheory_FinrankComp_finrank_comp_of_const
-- name    : GlobalTheory.FinrankComp.finrank_comp_of_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:57:57.926937+00:00
-- url     : https://prove2.me/theorems/fea88fa1-2d0d-4ddb-8669-576d97e30574
-- title:
--   Finrank Comp: finrank comp of const
-- statement:
--   The Finrank Comp construction uses the finrank comp of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L54-L65

import Mathlib
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqMulOfRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.FinrankComp

theorem GlobalTheory.FinrankComp.finrank_comp_of_const {X Y Z : Scheme.{0}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) [IsFinite φ] [Flat φ]
    [IsFinite ψ] [Flat ψ] (d : ℕ) (h : ∀ y, φ.finrank y = d) (z : Z) :
    (φ ≫ ψ).finrank z = d * ψ.finrank z := by sorry
