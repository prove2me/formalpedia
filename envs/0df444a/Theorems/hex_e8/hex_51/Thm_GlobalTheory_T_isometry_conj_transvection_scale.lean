-- Prove2me | Theorems.hex_e8.hex_51.Thm_GlobalTheory_T_isometry_conj_transvection_scale
-- name    : GlobalTheory.T.isometry_conj_transvection_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:22:44.494157+00:00
-- url     : https://prove2.me/theorems/e8517b64-1084-529a-99fb-98aae2d008db
-- title:
--   T: isometry conj transvection scale
-- statement:
--   The T construction uses the isometry conj transvection scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsometryConjTransvectionScaleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsometryConjTransvectionScaleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_50.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScale
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_8c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScaleStatement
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

theorem GlobalTheory.T.isometry_conj_transvection_scale : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (G g : Matrix (Fin N) (Fin N) E) (ξ : Fin N → E) (ε : E), IsIsom G g → g.mulVec ξ = ε • ξ → cc ε = ε → ε ≠ 0 → ∀ α : E, g * transvMat G ξ α = transvMat G ξ (ε ^ 2 * α) * g := by sorry
