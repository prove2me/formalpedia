-- Prove2me | Theorems.hex_dc.hex_a2.Thm_GlobalTheory_UnitaryCongruenceDetAny_det_eq_one
-- name    : GlobalTheory.UnitaryCongruenceDetAny.det_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:06:59.337484+00:00
-- url     : https://prove2.me/theorems/dca22ec4-d8c8-5179-8ced-2a25da89bc1a
-- title:
--   Unitary Congruence Det Any: det eq one
-- statement:
--   The Unitary Congruence Det Any construction uses the det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceDetEqOneOfThreeLe.lean#L11-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceDetEqOneOfThreeLe.lean#L11-L91

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThree
import Definitions.hex_3c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceDetEqOneOfThreeLe
import Theorems.hex_74.hex_93.Thm_GlobalTheory_CongruenceDet_det_eq_one
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fe.hex_57.Thm_GlobalTheory_UnitaryCongruenceDet_det_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix Polynomial
open GlobalTheory GlobalTheory.UnitaryCongruenceDetAny

theorem GlobalTheory.UnitaryCongruenceDetAny.det_eq_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r M : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (γ : GL (Fin r) E), 3 ≤ M → G.det ≠ 0 → Λ.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ → IsUStab G Λ γ → (∀ x ∈ Λ, ∃ y ∈ Λ, (γ : Matrix (Fin r) (Fin r) E).mulVec x - x = M • y) → (γ : Matrix (Fin r) (Fin r) E).det = 1 := by sorry
