-- Prove2me | Theorems.hex_f2.hex_fb.Thm_GlobalTheory_LeviHC_QuotMonic_quotIncl_injective
-- name    : GlobalTheory.LeviHC.QuotMonic.quotIncl_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:36:03.860604+00:00
-- url     : https://prove2.me/theorems/f2fbce36-08e7-5773-8533-508656e33eb5
-- title:
--   Quot Monic: quot Incl injective
-- statement:
--   The Quot Monic construction uses the quot Incl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicFactorFiniteMod.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicFactorFiniteMod.lean#L53-L55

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
variable {M : Type} [AddCommGroup M] [Module ℂ M] (M' K : Submodule ℂ M)
variable {M' K}

theorem GlobalTheory.LeviHC.QuotMonic.quotIncl_injective : Function.Injective (quotIncl M' K) := by sorry
