-- Prove2me | Theorems.hex_de.hex_97.Thm_GlobalTheory_CompanionTheory_PcB_reduce
-- name    : GlobalTheory.CompanionTheory.PcB.reduce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T04:21:09.392606+00:00
-- url     : https://prove2.me/theorems/de976808-67b7-52ad-b370-82bb1cf55123
-- title:
--   Pc B: reduce
-- statement:
--   The Pc B construction uses the reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantTermBound.lean#L210-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantTermBound.lean#L210-L235

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Theorems.hex_56.hex_86.Thm_GlobalTheory_CompanionTheory_FourierN_blk4_map_alt
import Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_halfTr
import Theorems.hex_ee.hex_bb.Thm_GlobalTheory_CompanionTheory_FourierN_exists_compact_cover
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_dc.hex_a7.Thm_GlobalTheory_MixedSignature_reduce
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective
import Theorems.hex_4c.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralBasisReduction_reduce
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective continuous_halfTr blk4_map_alt exists_compact_cover)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}

theorem GlobalTheory.CompanionTheory.PcB.reduce (M : Maps D hn) {Kz : Set (hermA D ρ)} {Kx : Set (Mx D ρ p)}
    (hKz : ∀ x, ∃ γ ∈ ratHerm D ρ, γ + x ∈ Kz) (hKx : ∀ x : Mx D ρ p, ∃ η, rat η + x ∈ Kx)
    (z : hermA D ρ) (x y : Mx D ρ p) : ∃ γ ∈ GF D n, ∃ a ∈ Kz, ∃ b ∈ Kx, ∃ c ∈ Kx,
      γ * (M.nzx z 0 * (M.nzx 0 x * M.sh y)) = M.nzx a 0 * (M.nzx 0 b * M.sh c) := by sorry
