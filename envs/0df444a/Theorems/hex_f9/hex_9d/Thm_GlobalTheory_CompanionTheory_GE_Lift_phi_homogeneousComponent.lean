-- Prove2me | Theorems.hex_f9.hex_9d.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_homogeneousComponent
-- name    : GlobalTheory.CompanionTheory.GE.Lift.phi_homogeneousComponent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:13:04.518168+00:00
-- url     : https://prove2.me/theorems/f99d10cb-7d22-5116-b36d-82fca814ca6e
-- title:
--   Lift: phi homogeneous Component
-- statement:
--   The Lift construction uses the phi homogeneous Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealFiltrationSaturated.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealFiltrationSaturated.lean#L101-L105

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Lift
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
variable {I N}

theorem GlobalTheory.CompanionTheory.GE.Lift.phi_homogeneousComponent (d e : ℕ) (p : MvPolynomial (Fin (N + 1)) (reesAlgebra I)) :
    phi I N d (homogeneousComponent e p) = homogeneousComponent e (phi I N d p) := by sorry
