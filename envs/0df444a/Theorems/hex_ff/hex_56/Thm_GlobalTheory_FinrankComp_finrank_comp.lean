-- Prove2me | Theorems.hex_ff.hex_56.Thm_GlobalTheory_FinrankComp_finrank_comp
-- name    : GlobalTheory.FinrankComp.finrank_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:55:39.542094+00:00
-- url     : https://prove2.me/theorems/ff568dc0-2de6-56f3-a1ea-65adc96ea3b1
-- title:
--   Finrank Comp: finrank comp
-- statement:
--   The Finrank Comp construction uses the finrank comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L67-L69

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

theorem GlobalTheory.FinrankComp.finrank_comp : ∀ {X Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] (φ : X ⟶ Y) (ψ : Y ⟶ Z) [IsFinite φ] [Flat φ] [IsFinite ψ] [Flat ψ] (d e : ℕ), (∀ y, φ.finrank y = d) → (∀ z, ψ.finrank z = e) → ∀ z, (φ ≫ ψ).finrank z = d * e := by sorry
