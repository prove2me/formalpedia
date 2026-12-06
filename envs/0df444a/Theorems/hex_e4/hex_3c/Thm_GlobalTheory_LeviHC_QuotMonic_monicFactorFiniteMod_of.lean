-- Prove2me | Theorems.hex_e4.hex_3c.Thm_GlobalTheory_LeviHC_QuotMonic_monicFactorFiniteMod_of
-- name    : GlobalTheory.LeviHC.QuotMonic.monicFactorFiniteMod_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:53.940912+00:00
-- url     : https://prove2.me/theorems/e43cf3c1-488e-5599-9b60-1bcf3d05117a
-- title:
--   Quot Monic: monic Factor Finite Mod of
-- statement:
--   The Quot Monic construction uses the monic Factor Finite Mod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicFactorFiniteMod.lean#L66-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicFactorFiniteMod.lean#L66-L152

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.QuotMonic
open Algebra

theorem GlobalTheory.LeviHC.QuotMonic.monicFactorFiniteMod_of (H : MonicFactorFinite) : MonicFactorFiniteMod := by sorry
