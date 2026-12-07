-- Prove2me | Theorems.hex_ec.hex_78.Thm_GlobalTheory_ArchDecay_SchLine_line_shift
-- name    : GlobalTheory.ArchDecay.SchLine.line_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:25.110953+00:00
-- url     : https://prove2.me/theorems/ec78d66c-1845-5aca-8ee1-4472a1b7f023
-- title:
--   Sch Line: line shift
-- statement:
--   The Sch Line construction uses the line shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzContinuousHasDerivAtArchimedeanLin.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzContinuousHasDerivAtArchimedeanLin.lean#L35-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanDecayOperatorApplyMemAdelicSchwartz
import Definitions.hex_8b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzContinuousHasDerivAtArchimedeanLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix ENNReal
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay GlobalTheory.ArchDecay.SchLine

theorem GlobalTheory.ArchDecay.SchLine.line_shift (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (x : κ → AF F) (v : κ → mixedEmbedding.mixedSpace F) (t s : ℝ) :
    x + (fun i => infAd F (s • v i)) = (x + fun i => infAd F (t • v i)) + fun i => infAd F ((s - t) • v i) := by sorry
