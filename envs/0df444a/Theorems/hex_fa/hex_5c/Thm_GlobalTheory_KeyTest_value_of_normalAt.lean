-- Prove2me | Theorems.hex_fa.hex_5c.Thm_GlobalTheory_KeyTest_value_of_normalAt
-- name    : GlobalTheory.KeyTest.value_of_normalAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:29:26.572722+00:00
-- url     : https://prove2.me/theorems/fa5cb075-c2de-54cf-9d56-ddd34ac1b58b
-- title:
--   Key Test: value of normal At
-- statement:
--   The Key Test construction uses the value of normal At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsKeyInRuleEqDiscriminant.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsKeyInRuleEqDiscriminant.lean#L23-L52

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtScale
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminant
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_33.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHomogeneousData
import Definitions.hex_f6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInRuleEqDiscriminant
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyTest
open GlobalTheory.KeyPow

theorem GlobalTheory.KeyTest.value_of_normalAt (κ : KeyIn ℂ → ℂˣ)
    (hH : ∀ (P : Out.PolAV (Sp ℂ)) (hg rig hr th hth v hv th' hth' v' hv') (a : ℂ)
      (M : Matrix (Fin P.g) (Fin P.g) ℂ), (∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i) →
      (∀ i, IsLieComb (M i) v (v' i)) →
      a ^ 8 * (κ ⟨P, hg, rig, hr, th', hth', v', hv'⟩ : ℂ) = M.det ^ 4 * κ ⟨P, hg, rig, hr, th, hth, v, hv⟩)
    (hN : ∀ (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ)
      (a b : Fin x.P.g → ℂ), (τ.IsSymm ∧ (τ.map Complex.im).PosDef ∧ (∀ i, a i = 0 ∨ a i = 1 / 2) ∧
        (∀ i, b i = 0 ∨ b i = 1 / 2) ∧
        (∀ z, z ∈ u.Λ ↔ ∃ m n : Fin x.P.g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) ∧
        u.IsRig x.rig ∧ u.IsFn x.th (thetaChar τ a b) ∧
        (∀ i, u.IsDiff (Pi.single i (2 * Real.pi * Complex.I)⁻¹) (x.v i))) → κ x = 1)
    (x : KeyIn ℂ) (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ)
    (hab : charHalf x.P.g a b) (hc : c ≠ 0) (hM : M.det ≠ 0) (hx : NormalAt x τ M a b c) :
    (κ x : ℂ) = M.det ^ 4 / c ^ 8 := by sorry
