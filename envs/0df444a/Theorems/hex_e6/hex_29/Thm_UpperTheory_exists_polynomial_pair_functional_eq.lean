-- Prove2me | Theorems.hex_e6.hex_29.Thm_UpperTheory_exists_polynomial_pair_functional_eq
-- name    : UpperTheory.exists_polynomial_pair_functional_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:12:55.978748+00:00
-- url     : https://prove2.me/theorems/e629d672-0a3f-5a16-a12c-5fd940995d00
-- title:
--   Upper Theory: exists polynomial pair functional eq
-- statement:
--   The Upper Theory construction uses the exists polynomial pair functional eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsPolynomialPairFunctionalEq.lean#L139-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsPolynomialPairFunctionalEq.lean#L139-L163

import Definitions.hex_1d.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalGammaFactorExponentialForm
import Definitions.hex_74.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FunctionalEquationFromContinuation
import Definitions.hex_1d.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EulerProductAdjointEqStandard
import Definitions.hex_0b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EulerProductNonvanishingRight
import Definitions.hex_cd.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta_EtaOK
import Definitions.hex_57.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsPolynomialPairFunctionalEq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.SmGL
open UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter GlobalTheory.HenQ UpperTheory.V.Z.Inf UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.Ad
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar)
open Ad3P.DihedralUnramifiedPlaces (toH)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL

theorem UpperTheory.exists_polynomial_pair_functional_eq :
    ∀ D : Ad3.Dat, Ad3.An D → ∀ (c₁ c₂ : HeckeCharacter ℚ) (δ : Bool) (S : Finset Ad3.Pl) (v : Ad3.Pl),
        Ad3.admitted D c₁ δ S → Ad3.admitted D c₂ (!δ) S → v ∈ S →
        (∀ u ∈ S, u ≠ v → Ram3 (D.ν u) (localChar c₁ u) ∧ Ram3 (D.ν u) (localChar c₂ u)) →
        ∃ β : ℂ[X], β ≠ 0 ∧ PairG (fun s => Ad3.eul D c₁ S s * Ad3.eul D c₂ S s)
          (fun s => Ad3.eul D c₁⁻¹ S (1 - s) * Ad3.eul D c₂⁻¹ S (1 - s)) β (Ideal.absNorm v.asIdeal : ℝ)
          (lin3 (D.ν v) (localChar c₁ v) * lin3 (D.ν v) (localChar c₂ v)) := by sorry
