-- Prove2me | Theorems.hex_eb.hex_8b.Thm_GlobalTheory_T_mul_descends_near_closed_fibre_of_embedding
-- name    : GlobalTheory.T.mul_descends_near_closed_fibre_of_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:02.208452+00:00
-- url     : https://prove2.me/theorems/eb8b5cdd-9c7d-55be-8961-72c8afd28895
-- title:
--   T: mul descends near closed fibre of embedding
-- statement:
--   The T construction uses the mul descends near closed fibre of embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulDescendsNearClosedFibreOfEmbeddingStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulDescendsNearClosedFibreOfEmbeddingStatement.lean#L10-L11

import Mathlib
import Definitions.hex_97.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbedding
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_71.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbeddingStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mul_descends_near_closed_fibre_of_embedding : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (M : Modif R) (G' : Over M.S) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (E : Emb M.π G') (N : Near M.π G') (fU : N.U.left ⟶ PSpace R E.N) (l : pullback N.U.hom M.π ⟶ E.H.toScheme), l ≫ E.H.ι = N.u → l ≫ E.f = pullback.fst _ _ ≫ fU → N.Law := by sorry
