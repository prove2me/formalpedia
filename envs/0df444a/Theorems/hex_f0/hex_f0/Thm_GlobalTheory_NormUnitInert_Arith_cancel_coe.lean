-- Prove2me | Theorems.hex_f0.hex_f0.Thm_GlobalTheory_NormUnitInert_Arith_cancel_coe
-- name    : GlobalTheory.NormUnitInert.Arith.cancel_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:07.780043+00:00
-- url     : https://prove2.me/theorems/f0f051a4-daab-5358-b71c-3838f6f06e03
-- title:
--   Arith: cancel coe
-- statement:
--   The Arith construction uses the cancel coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L19-L28

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]

theorem GlobalTheory.NormUnitInert.Arith.cancel_coe {P : Ideal (𝓞 K)} (hP : P ≠ ⊥) {A B : Submodule (𝓞 K) K}
    (h : coeSubmodule K P * A = coeSubmodule K P * B) : A = B := by sorry
