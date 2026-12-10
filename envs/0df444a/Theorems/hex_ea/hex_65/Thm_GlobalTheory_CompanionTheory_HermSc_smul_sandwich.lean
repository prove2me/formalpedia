-- Prove2me | Theorems.hex_ea.hex_65.Thm_GlobalTheory_CompanionTheory_HermSc_smul_sandwich
-- name    : GlobalTheory.CompanionTheory.HermSc.smul_sandwich
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:57:35.70473+00:00
-- url     : https://prove2.me/theorems/ea65cf7d-9cea-5773-aea3-979c8c722727
-- title:
--   Herm Sc: smul sandwich
-- statement:
--   The Herm Sc construction uses the smul sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulH.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulH.lean#L117-L118

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_8b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureConjugation
import Definitions.hex_fd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSmulH
import Theorems.hex_c6.hex_61.Thm_GlobalTheory_SplitLeviDet_smul_sandwich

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermSc
open GlobalTheory.CompanionTheory.IwaAd GlobalTheory.CompanionTheory.HermVol GlobalTheory.CompanionTheory.CgMod PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.HermSc.smul_sandwich (e : AE D) (A B x : Mx D n n) (h : e • x = x) : e • (A * x * B) = A * x * B := by sorry
