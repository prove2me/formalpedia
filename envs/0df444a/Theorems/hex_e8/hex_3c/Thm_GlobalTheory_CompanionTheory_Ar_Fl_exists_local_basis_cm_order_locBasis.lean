-- Prove2me | Theorems.hex_e8.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order.locBasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:46:28.904123+00:00
-- url     : https://prove2.me/theorems/e83c2adb-f7a3-5b5c-adb5-6099d8c924b4
-- title:
--   exists local basis cm order: loc Basis
-- statement:
--   The exists local basis cm order construction uses the loc Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DOkBasis.lean#L73-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DOkBasis.lean#L73-L145

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
variable (R : Type) [CommRing R] [IsDomain R] [CharZero R] (ℓ : ℕ) (hℓ : ℓ.Prime)
include hℓ

theorem GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order.locBasis [IsDedekindDomain R] [Module.Finite ℤ R] {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] : ∃ (g : ℕ) (b : Fin g → M), IsLocBasis R ℓ b := by sorry
