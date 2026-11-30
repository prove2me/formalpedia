-- Prove2me | Theorems.hex_f2.hex_9f.Thm_PositivityTheory_Xgn_A_ha_lattice_mem_of_testPt
-- name    : PositivityTheory.Xgn.A_ha_lattice.mem_of_testPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:23.26323+00:00
-- url     : https://prove2.me/theorems/f29f4ec4-58ad-5d8e-953a-fbfd54c1ac86
-- title:
--   A ha lattice: mem of test Pt
-- statement:
--   The A ha lattice construction uses the mem of test Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XHaLattice.lean#L30-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XHaLattice.lean#L30-L64

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsUniformDenominator
import Definitions.hex_98.hex_1e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XTestptExists
import Definitions.hex_7f.hex_c7.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_KrullDomain
import Definitions.hex_ed.hex_2e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XHaLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_ha_lattice

theorem PositivityTheory.Xgn.A_ha_lattice.mem_of_testPt {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) (p : ℕ)
    (hp : p.Prime) (hp0 : (p : Ω) ≠ 0) (hN : IsNoetherianRing R) (hF : IsFractionRing R Ω)
    (hI : IsIntegrallyClosedIn R Ω) (a : Ω) (m : ℕ) (hm : (p : Ω) ^ m * a ∈ R)
    (h : ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C),
      IsTestPt p R RC → algebraMap Ω C a ∈ RC) : a ∈ R := by sorry
