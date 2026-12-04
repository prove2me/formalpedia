-- Prove2me | Theorems.hex_fd.hex_7b.Thm_GlobalTheory_NormUnitInert_Arith_coprime_absNorm
-- name    : GlobalTheory.NormUnitInert.Arith.coprime_absNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:54:43.225568+00:00
-- url     : https://prove2.me/theorems/fd7bc833-d67a-5208-b896-405b856b21e7
-- title:
--   Arith: coprime abs Norm
-- statement:
--   The Arith construction uses the coprime abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L30-L51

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

theorem GlobalTheory.NormUnitInert.Arith.coprime_absNorm (p : ℕ) [hp : Fact p.Prime] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (h : I ⊔ Ideal.span {((p : ℕ) : 𝓞 K)} = ⊤) : Nat.Coprime (Ideal.absNorm I) p := by sorry
