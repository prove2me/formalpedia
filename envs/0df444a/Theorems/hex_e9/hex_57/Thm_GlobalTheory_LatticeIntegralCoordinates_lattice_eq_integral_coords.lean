-- Prove2me | Theorems.hex_e9.hex_57.Thm_GlobalTheory_LatticeIntegralCoordinates_lattice_eq_integral_coords
-- name    : GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:25.841404+00:00
-- url     : https://prove2.me/theorems/e9577375-0bb2-56b1-ad37-3d0ff35ad6fd
-- title:
--   Lattice Integral Coordinates: lattice eq integral coords
-- statement:
--   The Lattice Integral Coordinates construction uses the lattice eq integral coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEqIntegralCoords.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEqIntegralCoords.lean#L56-L62

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_5c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittBasis
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedQuadraticNormsTraceUniformizerFactsStatement
import Definitions.hex_16.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEqIntegralCoords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LatticeIntegralCoordinates

theorem GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords :
    ∀ (K : GlobalTheory.UnitLemma.UQ) (V : Type) [AddCommGroup V] [Module K.E V] [Module K.O V]
      [IsScalarTower K.O K.E V] [FiniteDimensional K.E V] (L : Submodule K.O V),
      L.FG → Submodule.span K.E (L : Set V) = ⊤ →
      ∃ b : Module.Basis (Fin (Module.finrank K.E V)) K.E V,
        ∀ y : V, y ∈ L ↔ ∀ i, b.repr y i ∈ (algebraMap K.O K.E).range := by sorry
