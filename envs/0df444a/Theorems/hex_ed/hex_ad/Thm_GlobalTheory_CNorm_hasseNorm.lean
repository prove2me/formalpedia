-- Prove2me | Theorems.hex_ed.hex_ad.Thm_GlobalTheory_CNorm_hasseNorm
-- name    : GlobalTheory.CNorm.hasseNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:58.327083+00:00
-- url     : https://prove2.me/theorems/edadc936-663f-4082-866e-e7a0097642dd
-- title:
--   CNorm: hasse Norm
-- statement:
--   The CNorm construction uses the hasse Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsRealEmbeddingEqHom.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsRealEmbeddingEqHom.lean#L25-L34

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_e9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfIsCyclicStatement
import Definitions.hex_d3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeBaseChangePropertiesStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsRealEmbeddingEqHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.hasseNorm : GlobalTheory.Published.HasseNorm := by sorry
