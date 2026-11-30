-- Prove2me | Theorems.hex_fa.hex_80.Thm_GlobalTheory_T_prod_rootPowerSum_map_galois_eq
-- name    : GlobalTheory.T.prod_rootPowerSum_map_galois_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:28:57.731072+00:00
-- url     : https://prove2.me/theorems/fa80a7a5-5aa8-45d3-b979-ae956d1a7ad5
-- title:
--   T: prod root Power Sum map galois eq
-- statement:
--   The T construction uses the prod root Power Sum map galois eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdRootPowerSumMapGaloisEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdRootPowerSumMapGaloisEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdRootPowerSumMapGaloisEq
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_98.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdRootPowerSumMapGaloisEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_rootPowerSum_map_galois_eq : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (θ : AlgebraicClosure F' →* ℂ) (k : ℕ) (P : F'[X]), ∏ t : F' ≃ₐ[F] F', rootSum θ k (P.map (t : F' →+* F')) = ∏ j ∈ Finset.range (Module.finrank F F'), rootSum θ (k * Nat.card F ^ j) P := by sorry
