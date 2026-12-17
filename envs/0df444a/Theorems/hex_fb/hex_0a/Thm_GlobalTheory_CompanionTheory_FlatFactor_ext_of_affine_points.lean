-- Prove2me | Theorems.hex_fb.hex_0a.Thm_GlobalTheory_CompanionTheory_FlatFactor_ext_of_affine_points
-- name    : GlobalTheory.CompanionTheory.FlatFactor.ext_of_affine_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:38:59.137285+00:00
-- url     : https://prove2.me/theorems/fb0a1d91-64e9-5a5e-adcc-eef7352d05a8
-- title:
--   Flat Factor: ext of affine points
-- statement:
--   The Flat Factor construction uses the ext of affine points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorThroughFiniteFlat.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorThroughFiniteFlat.lean#L19-L27

import Mathlib
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e7.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorThroughFiniteFlat
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatFactor

theorem GlobalTheory.CompanionTheory.FlatFactor.ext_of_affine_points {R : Type} [CommRing R] {W X : Over (Sp R)} (u v : W ⟶ X)
    (h : ∀ (S : Type) [CommRing S] [Algebra R S] (t : sp (R₀ := R) S ⟶ W), t ≫ u = t ≫ v) : u = v := by sorry
