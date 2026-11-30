-- Prove2me | Theorems.hex_f6.hex_f5.Thm_GlobalTheory_CM_NumInh_exists_data
-- name    : GlobalTheory.CM.NumInh.exists_data
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:35:02.512144+00:00
-- url     : https://prove2.me/theorems/f6f5af7c-0a31-598a-b024-1ac2ebfebb6e
-- title:
--   Num Inh: exists data
-- statement:
--   The Num Inh construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/DimPosOfHasType.lean#L109-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/DimPosOfHasType.lean#L109-L125

import Mathlib
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSecGeneric
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.NumInh
variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.NumInh.exists_data (hU : ThetaUnifAV) (hL : Out.Laws) {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ} (X : CMObj H K ρ σ₁ p q) :
    ∃ (FA : ∀ b, GenFib (X.A b).pol) (FB : GenFib X.B.pol) (hA : ∀ b, HermFam K (Fin (FA b).P₀.g → K))
      (hB : HermFam K (Fin FB.P₀.g → K))
      (M : ∀ j : Fin p ⊕ Fin q, (Fin (FA j.isLeft).P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)) (Λ : ℝ),
      (∀ b, 1 ≤ (FA b).P₀.g ∧ (FA b).IsHerm (hA b)) ∧ FB.IsHerm hB ∧ (∀ j, (FA j.isLeft).IsDiffOf FB (X.φ j) (M j)) ∧
      0 < Λ ∧ ∀ j (τ : E →+* ℂ), ‖τ (X.hh j : E)‖ ≤ Λ ^ 2 := by sorry
