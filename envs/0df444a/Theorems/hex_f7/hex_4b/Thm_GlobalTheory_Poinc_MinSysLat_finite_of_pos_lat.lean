-- Prove2me | Theorems.hex_f7.hex_4b.Thm_GlobalTheory_Poinc_MinSysLat_finite_of_pos_lat
-- name    : GlobalTheory.Poinc.MinSysLat.finite_of_pos_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:29:07.777603+00:00
-- url     : https://prove2.me/theorems/f74b8d65-633f-5286-8a78-4a0491d956f3
-- title:
--   Min Sys Lat: finite of pos lat
-- statement:
--   The Min Sys Lat construction uses the finite of pos lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinimiserSystemsPosCombinationDefiniteSum.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinimiserSystemsPosCombinationDefiniteSum.lean#L11-L22

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_36.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothCone
import Definitions.hex_c9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DicksonExistsFiniteSubfamilyBelow
import Definitions.hex_5f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsPosCombinationDefiniteSum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan GlobalTheory.LocM
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.MinSysLat

theorem GlobalTheory.Poinc.MinSysLat.finite_of_pos_lat {Y : Type} [AddCommGroup Y] {n : ℕ} (eb : Y ≃ₗ[ℤ] (Fin n → ℤ))
    (G : LinearMap.BilinForm ℤ Y) (hs : ∀ a b, G a b = G b a)
    (hn : ∀ x, 0 ≤ G x x) (hp : ∀ x, x ≠ 0 → 0 < G x x) (B : ℤ) : {x | G x x ≤ B}.Finite := by sorry
