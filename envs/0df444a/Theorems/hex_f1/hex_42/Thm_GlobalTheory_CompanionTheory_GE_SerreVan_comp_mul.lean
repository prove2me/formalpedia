-- Prove2me | Theorems.hex_f1.hex_42.Thm_GlobalTheory_CompanionTheory_GE_SerreVan_comp_mul
-- name    : GlobalTheory.CompanionTheory.GE.SerreVan.comp_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:20.442582+00:00
-- url     : https://prove2.me/theorems/f142e3e4-0760-5cf0-8275-f5c4e238e85c
-- title:
--   Serre Van: comp mul
-- statement:
--   The Serre Van construction uses the comp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L16-L22

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_35.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectiveCharts
import Definitions.hex_30.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Saturation
import Definitions.hex_a8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.SerreVan
variable {B : Type} [CommRing B] {M : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.CompanionTheory.GE.SerreVan.comp_mul {a : MvPolynomial (Fin M) B} {e : ℕ} (ha : a.IsHomogeneous e) (d : ℕ)
    (f : MvPolynomial (Fin M) B) :
    homogeneousComponent (e + d) (a * f) = a * homogeneousComponent d f := by sorry
