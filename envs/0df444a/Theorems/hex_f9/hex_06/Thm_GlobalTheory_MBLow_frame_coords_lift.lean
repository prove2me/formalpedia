-- Prove2me | Theorems.hex_f9.hex_06.Thm_GlobalTheory_MBLow_frame_coords_lift
-- name    : GlobalTheory.MBLow.frame_coords_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:38:08.740912+00:00
-- url     : https://prove2.me/theorems/f906664a-6a9d-588b-aaf3-8b37ecd9d3f2
-- title:
--   MBLow: frame coords lift
-- statement:
--   The MBLow construction uses the frame coords lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyValueTwoFibresLocalRing.lean#L22-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyValueTwoFibresLocalRing.lean#L22-L82

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsBaseChangePolarisedDatumStatement
import Definitions.hex_10.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantsJetsLocalDomainStatement
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumPolarisedAbelianLocalDomainStatement
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinatesIntegralOfLinearlyIndependentReductioStatement
import Definitions.hex_1a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumFibreOfGrpPullbackStatement
import Definitions.hex_d2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFirstJetsLinearIndependentStatement
import Definitions.hex_bc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScalarMatrixBetweenKeyDataStatement
import Definitions.hex_2d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsChangeSectionBasisStatement
import Definitions.hex_95.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyValueTwoFibresLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow

theorem GlobalTheory.MBLow.frame_coords_lift {W K₀ K₁ : Type} [CommRing W] [IsDomain W] [Field K₀] [Field K₁] (i₀ : W →+* K₀) (i₁ : W →+* K₁)
    (hi₀ : Function.Injective i₀) (hi₁ : ∀ a, i₁ a ≠ 0 → IsUnit a) {I : Type} {g : ℕ} (ϑ ϑ' : I → W)
    (J J' : I → Fin g → W)
    (hind : ∀ (c₀ : K₁) (c : Fin g → K₁), (∀ i, c₀ * i₁ (ϑ' i) + ∑ j, c j * i₁ (J' i j) = 0) → c₀ = 0 ∧ c = 0)
    (a₀ : K₀) (M₀ : Matrix (Fin g) (Fin g) K₀) (c₀ : Fin g → K₀)
    (h0ϑ : ∀ i, i₀ (ϑ i) = a₀ * i₀ (ϑ' i))
    (h0J : ∀ i j, i₀ (J i j) = a₀ * ∑ l, M₀ j l * i₀ (J' i l) + c₀ j * i₀ (ϑ' i))
    (a₁ : K₁) (M₁ : Matrix (Fin g) (Fin g) K₁) (c₁ : Fin g → K₁) (ha₁ : a₁ ≠ 0)
    (h1ϑ : ∀ i, i₁ (ϑ i) = a₁ * i₁ (ϑ' i))
    (h1J : ∀ i j, i₁ (J i j) = a₁ * ∑ l, M₁ j l * i₁ (J' i l) + c₁ j * i₁ (ϑ' i)) :
    ∃ (a : W) (M : Matrix (Fin g) (Fin g) W), i₀ a = a₀ ∧ i₁ a = a₁ ∧ i₀.mapMatrix M = M₀ ∧
      i₁.mapMatrix M = M₁ := by sorry
