-- Prove2me | Theorems.hex_e6.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_isHT_add_nsmul
-- name    : GlobalTheory.CompanionTheory.Ar.HtLatModel.isHT_add_nsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:18:23.697245+00:00
-- url     : https://prove2.me/theorems/e6b3cf47-e92a-4cc0-8a85-672f9fb44077
-- title:
--   Ht Lat Model: is HT add nsmul
-- statement:
--   The Ht Lat Model construction uses the is HT add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L136-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L136-L147

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.HtLatModel.isHT_add_nsmul {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : BT.QFGroup R T)
    {x : Spec (CommRingCat.of R) ⟶ X} (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L]
    (M : LieModel G x L) (N : ℕ) (χ : T →* Rˣ) (w w' : Module.Dual R L) (h : Γ.IsHT i M N χ w) :
    Γ.IsHT i M N χ (w + (N : R) • w') := by sorry
