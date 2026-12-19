-- Prove2me | Theorems.hex_fb.hex_0d.Thm_UpperTheory_V_KernelIndexFullLattice_bandDom_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.bandDom_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:39:29.652712+00:00
-- url     : https://prove2.me/theorems/fb0d54af-aba1-5965-9eee-0e3c043fadc9
-- title:
--   Kernel Index Full Lattice: band Dom holds
-- statement:
--   The Kernel Index Full Lattice construction uses the band Dom holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/BandDom.lean#L54-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/BandDom.lean#L54-L78

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
import Definitions.hex_b4.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_BandDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.DiscSpec
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.V.KernelIndexFullLattice

theorem UpperTheory.V.KernelIndexFullLattice.bandDom_holds :
    UpperTheory.V.KernelIndexFullLattice.BandDom := by sorry
