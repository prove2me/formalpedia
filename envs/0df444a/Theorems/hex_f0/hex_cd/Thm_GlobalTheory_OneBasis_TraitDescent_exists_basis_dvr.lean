-- Prove2me | Theorems.hex_f0.hex_cd.Thm_GlobalTheory_OneBasis_TraitDescent_exists_basis_dvr
-- name    : GlobalTheory.OneBasis.TraitDescent.exists_basis_dvr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:06:59.751485+00:00
-- url     : https://prove2.me/theorems/f0cdc7c3-4b74-5114-bc43-89f4bc24cecf
-- title:
--   Trait Descent: exists basis dvr
-- statement:
--   The Trait Descent construction uses the exists basis dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L69-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L69-L93

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {W K W' K' M₀ M₁ M₀' M₁' : Type} [CommRing W] [CommRing K] [CommRing W'] [CommRing K']
  [AddCommGroup M₀] [Module W M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₀'] [Module W' M₀']
  [AddCommGroup M₁'] [Module K' M₁'] {io : W →+* W'} {a : W →+* K} {a' : W' →+* K'} {io' : K →+* K'}

theorem GlobalTheory.OneBasis.TraitDescent.exists_basis_dvr {W W' : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CommRing W'] [IsDomain W']
    (io : W →+* W') (hio : Function.Injective io) (hf : io.Finite) :
    ∃ (m : ℕ) (β : Fin m → W') (u v : Fin m → W), ∑ k, io (u k) * β k = 1 ∧ ∑ k, v k * u k = 1 ∧
      (∀ y, ∃ c : Fin m → W, y = ∑ k, io (c k) * β k) ∧
      ∀ c : Fin m → W, ∑ k, io (c k) * β k = 0 → ∀ k, c k = 0 := by sorry
