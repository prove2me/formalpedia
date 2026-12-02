-- Prove2me | Theorems.hex_e5.hex_5f.Thm_GlobalTheory_Dict_VacForm_heis_fix
-- name    : GlobalTheory.Dict.VacForm.heis_fix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:19:37.707354+00:00
-- url     : https://prove2.me/theorems/e55fdbde-2583-57b5-99e9-fd30e817870c
-- title:
--   Vac Form: heis fix
-- statement:
--   The Vac Form construction uses the heis fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PeriodCoordinateThetaOfSignedHeisenbergVacuum.lean#L388-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PeriodCoordinateThetaOfSignedHeisenbergVacuum.lean#L388-L434

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocycl
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_f9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.Dict.VacForm.heis_fix (hs : IsSympl X bas) (hn : Even n) {w : E} {L : Lt E r} {v ψ : TF n g}
    (hv : IsVac X bas w (tens (stdL E n) L) v) (hψ : IsSB ψ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    {h τ : Matrix (Fin g) (Fin g) ℂ} (hh : IsUnit h.det) (hτ : τ ∈ Siegel (Fin g))
    (e1 : can h τ ψ = thA X bas idx v x) (e2 : hf h τ = Dict.hx X bas idx x)
    {u : Fin r → E} (hu : u ∈ L) (k : Fin n) {a b : Matrix (Fin n) (Fin g) ℚ}
    (h0 : ∀ l, l ≠ k → a l = 0 ∧ b l = 0)
    (h1 : h *ᵥ pv X idx x u = qv (a k) + τ *ᵥ qv (b k)) :
    eps1 X w u • heisS a b ψ = ψ := by sorry
