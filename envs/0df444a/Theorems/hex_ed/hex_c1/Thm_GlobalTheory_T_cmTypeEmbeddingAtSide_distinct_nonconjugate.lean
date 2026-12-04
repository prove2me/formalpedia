-- Prove2me | Theorems.hex_ed.hex_c1.Thm_GlobalTheory_T_cmTypeEmbeddingAtSide_distinct_nonconjugate
-- name    : GlobalTheory.T.cmTypeEmbeddingAtSide_distinct_nonconjugate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:30:24.058512+00:00
-- url     : https://prove2.me/theorems/edc11282-9e2f-5f05-9111-e3a26ac87a14
-- title:
--   T: cm Type Embedding At Side distinct nonconjugate
-- statement:
--   The T construction uses the cm Type Embedding At Side distinct nonconjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmTypeEmbeddingAtSideDistinctNonconjugateStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmTypeEmbeddingAtSideDistinctNonconjugateStatement.lean#L7-L8

import Mathlib
import Definitions.hex_35.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeEmbeddingAtSideDistinctNonconjugate
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeEmbeddingAtSideDistinctNonconjugateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmTypeEmbeddingAtSide_distinct_nonconjugate : ∀ (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw) (b : Bool), GlobalTheory.AlgWtF.CMDist (kEmbT D T i b) := by sorry
