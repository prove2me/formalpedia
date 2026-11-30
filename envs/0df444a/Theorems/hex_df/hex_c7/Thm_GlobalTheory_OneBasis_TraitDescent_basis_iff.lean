-- Prove2me | Theorems.hex_df.hex_c7.Thm_GlobalTheory_OneBasis_TraitDescent_basis_iff
-- name    : GlobalTheory.OneBasis.TraitDescent.basis_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:06:59.229079+00:00
-- url     : https://prove2.me/theorems/dfc7f40f-16f3-5245-9c45-d18367059269
-- title:
--   Trait Descent: basis iff
-- statement:
--   The Trait Descent construction uses the basis iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L273-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L273-L278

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
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ) {R R' : Type} [CommRing R] [CommRing R']
variable {G L N} (hL : L.IsLB)
include hL

theorem GlobalTheory.OneBasis.TraitDescent.basis_iff {χ : Sp R ⟶ Z} {n : ℕ} (b : Fin n → Sc G L N χ) :
    BasisAlong G L N (𝟙 (Over.mk χ)) b ↔ ∀ t : Sc G L N χ, ∃! c : Fin n → R, t = ∑ i, c i • b i := by sorry
