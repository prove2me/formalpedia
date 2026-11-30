-- Prove2me | Theorems.hex_e0.hex_2a.Thm_GlobalTheory_FixedNormCls_mem_under_iff
-- name    : GlobalTheory.FixedNormCls.mem_under_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:04.697202+00:00
-- url     : https://prove2.me/theorems/e02aebe3-28b1-5542-a71e-9c4457795f6a
-- title:
--   Fixed Norm Cls: mem under iff
-- statement:
--   The Fixed Norm Cls construction uses the mem under iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L258-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L258-L262

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls

theorem GlobalTheory.FixedNormCls.mem_under_iff (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (m : ℤ) :
    m ∈ (w.under ℤ).asIdeal ↔ w.valuation L (m : L) < 1 := by sorry
