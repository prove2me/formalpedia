-- Prove2me | Theorems.hex_fe.hex_04.Thm_GlobalTheory_StdFrameCong_selfDual_lattice_coords_smul_ringOfIntegers_mem
-- name    : GlobalTheory.StdFrameCong.selfDual_lattice_coords_smul_ringOfIntegers_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:23.749571+00:00
-- url     : https://prove2.me/theorems/fe046e04-056f-5899-9ee2-ed5f9427240a
-- title:
--   Std Frame Cong: self Dual lattice coords smul ring Of Integers mem
-- statement:
--   The Std Frame Cong construction uses the self Dual lattice coords smul ring Of Integers mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L146-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L146-L157

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {D : D7}

theorem GlobalTheory.StdFrameCong.selfDual_lattice_coords_smul_ringOfIntegers_mem (V : HSp D) (y : 𝓞 D.host.E) (x : Fin V.rank → D.host.E) (hx : x ∈ L0c D V) :
    (fun i => (y : D.host.E) * x i) ∈ L0c D V := by sorry
