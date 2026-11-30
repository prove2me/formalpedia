-- Prove2me | Theorems.hex_e1.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Lat_isVB_line
-- name    : GlobalTheory.CompanionTheory.Ar.Lat.isVB_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:38:48.154948+00:00
-- url     : https://prove2.me/theorems/e1bcdb60-0e99-4c95-94b5-91022466ce3e
-- title:
--   Lat: is VB line
-- statement:
--   The Lat construction uses the is VB line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsVBOneOfChartGenerators.lean#L196-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsVBOneOfChartGenerators.lean#L196-L201

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.Lat
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.Lat.isVB_line {o : Type} [CommRing o] [Algebra o Ω] (h : CoordTie o ξ x) {d : ℕ} {L : Lat ξ Ω}
    (hL : ∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → L p = Submodule.span (regAt ξ p) {x c ^ d}) :
    L.IsVB 1 ⊤ := by sorry
