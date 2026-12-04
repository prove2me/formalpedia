-- Prove2me | Theorems.hex_ed.hex_d1.Thm_GlobalTheory_HoweR_QuadT_negT_fockAct2_quad
-- name    : GlobalTheory.HoweR.QuadT.negT_fockAct2_quad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:10:31.066892+00:00
-- url     : https://prove2.me/theorems/edd18ad2-7a8e-5db3-a2d3-4a7cdab8209e
-- title:
--   Quad T: neg T fock Act2 quad
-- statement:
--   The Quad T construction uses the neg T fock Act2 quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegTransposeFockSecondActionQuadraticModCoinvari.lean#L116-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegTransposeFockSecondActionQuadraticModCoinvari.lean#L116-L141

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_49.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvari
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.QuadT

theorem GlobalTheory.HoweR.QuadT.negT_fockAct2_quad : ∀ (P Q R S : ℕ) (x : ℂ), ∃ α β : ℂ, ∀ a b f,
    qop (negT (units (fockAct2 P Q R S))) α β a b f ∈ coinv P Q R S x := by sorry
