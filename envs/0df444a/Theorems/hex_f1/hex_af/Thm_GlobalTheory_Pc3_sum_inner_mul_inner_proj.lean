-- Prove2me | Theorems.hex_f1.hex_af.Thm_GlobalTheory_Pc3_sum_inner_mul_inner_proj
-- name    : GlobalTheory.Pc3.sum_inner_mul_inner_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:27.283841+00:00
-- url     : https://prove2.me/theorems/f1af7bca-6b62-5907-98a2-45179103ff10
-- title:
--   Pc3: sum inner mul inner proj
-- statement:
--   The Pc3 construction uses the sum inner mul inner proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerMulInnerProj.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerMulInnerProj.lean#L13-L39

import Mathlib
import Definitions.hex_72.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerMulInnerProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Pc3
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (L : Submodule ℂ U)
  [FiniteDimensional ℂ L]

theorem GlobalTheory.Pc3.sum_inner_mul_inner_proj [L.HasOrthogonalProjection] (a c : U) :
    ∑ j, ⟪a, (stdOrthonormalBasis ℂ L j : U)⟫_ℂ * ⟪(stdOrthonormalBasis ℂ L j : U), c⟫_ℂ =
      ⟪a, c⟫_ℂ - ⟪a - L.starProjection a, c - L.starProjection c⟫_ℂ := by sorry
