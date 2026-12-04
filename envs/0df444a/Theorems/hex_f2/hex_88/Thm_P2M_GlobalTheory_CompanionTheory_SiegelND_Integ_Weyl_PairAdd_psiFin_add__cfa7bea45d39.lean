-- Prove2me | Theorems.hex_f2.hex_88.Thm_P2M_GlobalTheory_CompanionTheory_SiegelND_Integ_Weyl_PairAdd_psiFin_add__cfa7bea45d39
-- name    : P2M_GlobalTheory_CompanionTheory_SiegelND_Integ_Weyl_PairAdd_psiFin_add__cfa7bea45d39
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:03:57.882586+00:00
-- url     : https://prove2.me/theorems/f28834bd-3da7-5006-a729-9024f2bfe6c7
-- title:
--   P2 M Global Theory Companion Theory Siegel ND Integ Weyl Pair Add psi Fin add  cfa7bea45d39: P2 M Global Theory Companion Theory Siegel ND Integ Weyl Pair Add psi Fin add  cfa7bea45d39
-- statement:
--   The P2 M Global Theory Companion Theory Siegel ND Integ Weyl Pair Add psi Fin add  cfa7bea45d39 construction uses the P2 M Global Theory Companion Theory Siegel ND Integ Weyl Pair Add psi Fin add  cfa7bea45d39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairingBiadditive.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairingBiadditive.lean#L25-L31

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatTuple
import Definitions.hex_a2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SchwartzBruhatEqSumPure
import Definitions.hex_8c.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterArchimedeanFormStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_50.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingBiadditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua
open NumberField
open GlobalTheory.CompanionTheory.SiegelND.Integ.Weyl GlobalTheory.CompanionTheory.SW.Core
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Weyl GlobalTheory.CompanionTheory.SiegelND.Integ.Weyl.PairAdd

theorem P2M_GlobalTheory_CompanionTheory_SiegelND_Integ_Weyl_PairAdd_psiFin_add__cfa7bea45d39 (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (x y : Af F) :
    psiFin F ψ (x + y) = psiFin F ψ x * psiFin F ψ y := by sorry

alias «GlobalTheory».«CompanionTheory».«SiegelND».«Integ».«Weyl».«PairAdd».«psiFin_add'» := P2M_GlobalTheory_CompanionTheory_SiegelND_Integ_Weyl_PairAdd_psiFin_add__cfa7bea45d39
