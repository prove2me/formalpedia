-- Prove2me | Theorems.hex_e7.hex_17.Thm_GlobalTheory_CM_FamCompare_exists_period
-- name    : GlobalTheory.CM.FamCompare.exists_period
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:15.094157+00:00
-- url     : https://prove2.me/theorems/e7175d7d-3df6-539a-9b30-b404b2b19e3f
-- title:
--   Fam Compare: exists period
-- statement:
--   The Fam Compare construction uses the exists period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L454-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L454-L563

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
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
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open scoped TensorProduct
open PeriodMapPresentation

theorem GlobalTheory.CM.FamCompare.exists_period (D : Datum H) (N₁ N₂ : Submodule (𝓞 E) D.La) (hs : ∀ z, ∃ n : ℕ, 0 < n ∧ n • z ∈ N₁ ⊔ N₂)
    (ho : ∀ x ∈ N₁, ∀ y ∈ N₂, D.EF x y = 0) (p₁ : ∀ x ∈ N₁, 0 ≤ H.rt0.im * D.EF (H.w0 • x) x)
    (p₂ : ∀ x ∈ N₂, H.rt0.im * D.EF (H.w0 • x) x ≤ 0) {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    (hty : Geo.Tor.IsTypeFn H D.p D.q ty) :
    ∃ (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe),
      N₁ ≤ PureType.lat hP H.rt0 ∧ N₂ ≤ PureType.lat hP (-H.rt0) := by sorry
