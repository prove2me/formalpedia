-- Prove2me | Theorems.hex_e7.hex_73.Thm_PositivityTheory_UnitarySelfGeneration_lattices_agree_of_height_one
-- name    : PositivityTheory.UnitarySelfGeneration.lattices_agree_of_height_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:51:03.584904+00:00
-- url     : https://prove2.me/theorems/e773881a-a99a-51c1-8f01-5341c2b08336
-- title:
--   Unitary Self Generation: lattices agree of height one
-- statement:
--   The Unitary Self Generation construction uses the lattices agree of height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LatticesAgreeOfHeightOne.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LatticesAgreeOfHeightOne.lean#L75-L79

import Mathlib
import Definitions.hex_51.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuadraticCharacterPrescribedPlaces
import Definitions.hex_fa.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosedStatement
import Definitions.hex_e0.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPointLocalizationPrimeStatement
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_a8.hex_01.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LatticesAgreeOfHeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.lattices_agree_of_height_one : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [IsLocallyNoetherian X], IsCptGen ξ → ∀ (T : Set (Cpt ξ)), (∀ p ∈ T, ∀ q : Cpt ξ, q.1 ⤳ p.1 → q ∈ T) → (∀ p ∈ T, IsIntegrallyClosed (X.presheaf.stalk p.1)) → ∀ (E : Type) [AddCommGroup E] [Module Ω E] (L L' : Lat ξ E) (r : ℕ) (V : Submodule Ω E), L.IsVBOn T r V → L'.IsVBOn T r V → (∀ p ∈ T, ringKrullDim (X.presheaf.stalk p.1) = 1 → L p = L' p) → ∀ p ∈ T, L p = L' p := by sorry
