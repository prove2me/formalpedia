-- Prove2me | Theorems.hex_f0.hex_7c.Thm_GlobalTheory_T_glCornerEmbedding_diagonalTorus_eq_snoc_one
-- name    : GlobalTheory.T.glCornerEmbedding_diagonalTorus_eq_snoc_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:20:47.424697+00:00
-- url     : https://prove2.me/theorems/f07ca33d-3473-53aa-a817-1150a0d1f2b1
-- title:
--   T: gl Corner Embedding diagonal Torus eq snoc one
-- statement:
--   The T construction uses the gl Corner Embedding diagonal Torus eq snoc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlCornerEmbeddingDiagonalTorusEqSnocOneStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlCornerEmbeddingDiagonalTorusEqSnocOneStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ec.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlCornerEmbeddingDiagonalTorusEqSnocOne
import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_a9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlCornerEmbeddingDiagonalTorusEqSnocOneStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.glCornerEmbedding_diagonalTorus_eq_snoc_one : ∀ (R : Type) [CommRing R] (m : ℕ) (t : Fin m → Rˣ), corner (diagT R (Fin m) t) = diagT R (Fin (m + 1)) (Fin.snoc t 1) := by sorry
