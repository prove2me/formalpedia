-- Prove2me | Theorems.hex_e3.hex_ee.Thm_GlobalTheory_CompanionTheory_UnitLattice_conj_mem_unitGL
-- name    : GlobalTheory.CompanionTheory.UnitLattice.conj_mem_unitGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:23:21.280209+00:00
-- url     : https://prove2.me/theorems/e3ee4634-c5c6-519c-96c9-fd2fa9b9ee9e
-- title:
--   Unit Lattice: conj mem unit GL
-- statement:
--   The Unit Lattice construction uses the conj mem unit GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFourthProperty.lean#L71-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFourthProperty.lean#L71-L90

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_4d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFourthProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitLattice
open PositivityTheory.Rg.Tf.Loc
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.UnitLattice.conj_mem_unitGL {F : Type*} [Field F] [ValuativeRel F] {Γ c g : GL (Fin n) F} {p q : F[X]}
    (hp : (c : Matrix (Fin n) (Fin n) F) = aeval (Γ : Matrix (Fin n) (Fin n) F) p)
    (hpi : ∀ i, p.coeff i ∈ intO F)
    (hq : ((c⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = aeval (Γ : Matrix (Fin n) (Fin n) F) q)
    (hqi : ∀ i, q.coeff i ∈ intO F)
    (hΓ : g⁻¹ * Γ * g ∈ unitGL (n := Fin n) F) :
    g⁻¹ * c * g ∈ unitGL (n := Fin n) F := by sorry
