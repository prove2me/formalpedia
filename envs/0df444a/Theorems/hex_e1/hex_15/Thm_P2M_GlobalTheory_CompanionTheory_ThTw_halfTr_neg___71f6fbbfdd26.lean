-- Prove2me | Theorems.hex_e1.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_ThTw_halfTr_neg___71f6fbbfdd26
-- name    : P2M_GlobalTheory_CompanionTheory_ThTw_halfTr_neg___71f6fbbfdd26
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:46:24.331692+00:00
-- url     : https://prove2.me/theorems/e115c0fc-e1ea-570b-a00c-195948e32a6a
-- title:
--   P2 M Global Theory Companion Theory Th Tw half Tr neg   71f6fbbfdd26: P2 M Global Theory Companion Theory Th Tw half Tr neg   71f6fbbfdd26
-- statement:
--   The P2 M Global Theory Companion Theory Th Tw half Tr neg   71f6fbbfdd26 construction uses the P2 M Global Theory Companion Theory Th Tw half Tr neg   71f6fbbfdd26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTwistIdentity.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTwistIdentity.lean#L65-L66

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Definitions.hex_ac.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.EisCovar PositivityTheory.GramSchwartzFunctions.EC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTw
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}

theorem P2M_GlobalTheory_CompanionTheory_ThTw_halfTr_neg___71f6fbbfdd26 (a : AE D) : halfTr (-a) = -halfTr a := by sorry

alias «GlobalTheory».«CompanionTheory».«ThTw».«halfTr_neg''» := P2M_GlobalTheory_CompanionTheory_ThTw_halfTr_neg___71f6fbbfdd26
