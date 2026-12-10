-- Prove2me | Theorems.hex_fd.hex_77.Thm_P2M_PositivityTheory_Rg_Sw_Glob_AW_eq_one_of_triv___d034134a7bf2
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_AW_eq_one_of_triv___d034134a7bf2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T15:05:41.054176+00:00
-- url     : https://prove2.me/theorems/fd778982-73ae-584f-bfff-4af75361b595
-- title:
--   P2 M Positivity Theory Rg Sw Glob AW eq one of triv   d034134a7bf2: P2 M Positivity Theory Rg Sw Glob AW eq one of triv   d034134a7bf2
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob AW eq one of triv   d034134a7bf2 construction uses the P2 M Positivity Theory Rg Sw Glob AW eq one of triv   d034134a7bf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayAB.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayAB.lean#L34-L44

import Definitions.hex_1d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayAA
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_08.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayAB
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 100000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.AW
variable {D : D7} {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_Glob_AW_eq_one_of_triv___d034134a7bf2 {θ : InfFam D} {τ : D.what₂.Tau} {ι : GR n →* G D n} (hι : IsPlaceEmb θ τ ι) {y : GR n}
    (hy : IsTrivAt θ τ (ι y)) : y = 1 := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«AW».«eq_one_of_triv_ι» := P2M_PositivityTheory_Rg_Sw_Glob_AW_eq_one_of_triv___d034134a7bf2
