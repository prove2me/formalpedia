-- Prove2me | Theorems.hex_f0.hex_3c.Thm_GlobalTheory_T_character_trivial_on_integral_transvections
-- name    : GlobalTheory.T.character_trivial_on_integral_transvections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:23:41.445899+00:00
-- url     : https://prove2.me/theorems/f03c0ded-1ce5-56a9-912a-c6d556d57ff8
-- title:
--   T: character trivial on integral transvections
-- statement:
--   The T construction uses the character trivial on integral transvections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnIntegralTransvectionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnIntegralTransvectionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9a.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnIntegralTransvections
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnIntegralTransvectionsStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.character_trivial_on_integral_transvections : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N), 1 < Module.finrank ℚ E / 2 → ∀ (φ : X.Γ →* Multiplicative ℝ) (ξ : Fin N → E) (s : E), ξ ∈ X.Λ → herm X.Gm ξ ξ = 0 → cc s = s → IsIntegral ℤ s → ∀ γ : X.Γ, ((γ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) = transvMat X.Gm ξ (X.m * s * X.κ0) → φ γ = 1 := by sorry
