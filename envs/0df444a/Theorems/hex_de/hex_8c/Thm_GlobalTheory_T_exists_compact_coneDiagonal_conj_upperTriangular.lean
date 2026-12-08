-- Prove2me | Theorems.hex_de.hex_8c.Thm_GlobalTheory_T_exists_compact_coneDiagonal_conj_upperTriangular
-- name    : GlobalTheory.T.exists_compact_coneDiagonal_conj_upperTriangular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T04:25:56.771479+00:00
-- url     : https://prove2.me/theorems/de8c50e0-1d13-596d-b841-270df84c5a3b
-- title:
--   T: exists compact cone Diagonal conj upper Triangular
-- statement:
--   The T construction uses the exists compact cone Diagonal conj upper Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactConeDiagonalConjUpperTriangularStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactConeDiagonalConjUpperTriangularStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactConeDiagonalConjUpperTriangular
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactConeDiagonalConjUpperTriangularStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_compact_coneDiagonal_conj_upperTriangular : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ω : Set (GL (Fin a) (Cinf E))), IsCompact ω → (∀ b ∈ ω, b.val.BlockTriangular id) → ∀ t : ℝ, 0 < t → ∃ Ω : Set (GL (Fin a) (Cinf E)), IsCompact Ω ∧ ∀ (r : Fin a → ℝ) (d : GL (Fin a) (Cinf E)), (∀ i, 0 < r i) → (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) → d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) → ∀ b ∈ ω, d⁻¹ * b * d ∈ Ω := by sorry
