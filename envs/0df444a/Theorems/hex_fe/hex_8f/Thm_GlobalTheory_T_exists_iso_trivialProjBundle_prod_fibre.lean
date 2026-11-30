-- Prove2me | Theorems.hex_fe.hex_8f.Thm_GlobalTheory_T_exists_iso_trivialProjBundle_prod_fibre
-- name    : GlobalTheory.T.exists_iso_trivialProjBundle_prod_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:12.79675+00:00
-- url     : https://prove2.me/theorems/fe8fabb7-5754-5900-be8c-fa72e3976870
-- title:
--   T: exists iso trivial Proj Bundle prod fibre
-- statement:
--   The T construction uses the exists iso trivial Proj Bundle prod fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoTrivialProjBundleProdFibreStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoTrivialProjBundleProdFibreStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoTrivialProjBundleProdFibre
import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoTrivialProjBundleProdFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_iso_trivialProjBundle_prod_fibre : ∀ (q N : ℕ) (F : PSh), Inv q (disc.obj F) → ∃ θ : disc.obj F ⨯ fibQ q N ≅ pullback (trivV N (disc.obj F)) (PGL.pr N), θ.hom ≫ pullback.fst _ _ = prod.fst ∧ θ.hom ≫ pullback.snd _ _ ≫ PGL.line N = prod.snd ≫ lineQ q N := by sorry
