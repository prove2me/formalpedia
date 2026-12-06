-- Prove2me | Theorems.hex_fe.hex_9c.Thm_GlobalTheory_NormUnitInert_Arith_idealDescent_conjInvariant_of_inverse
-- name    : GlobalTheory.NormUnitInert.Arith.idealDescent_conjInvariant_of_inverse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:02:59.098816+00:00
-- url     : https://prove2.me/theorems/fe9c768e-dede-52e9-a328-058e9df1daab
-- title:
--   Arith: ideal Descent conj Invariant of inverse
-- statement:
--   The Arith construction uses the ideal Descent conj Invariant of inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L131-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L131-L204

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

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
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}

theorem GlobalTheory.NormUnitInert.Arith.idealDescent_conjInvariant_of_inverse (hb : ∀ x, x ∈ 𝔟 ↔ c x ∈ 𝔞) (hab : 𝔞 * 𝔟 = 1) :
    Cnd c 𝔞 (Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟) := by sorry
