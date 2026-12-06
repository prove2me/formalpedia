-- Prove2me | Theorems.hex_ec.hex_94.Thm_GlobalTheory_ArchFourier_traceDot_apply
-- name    : GlobalTheory.ArchFourier.traceDot_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:58:03.560915+00:00
-- url     : https://prove2.me/theorems/ec94577a-07dc-5eca-ab3d-505cbd0fe93b
-- title:
--   Arch Fourier: trace Dot apply
-- statement:
--   The Arch Fourier construction uses the trace Dot apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchimedeanSchwartzTraceFourierBijective.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchimedeanSchwartzTraceFourierBijective.lean#L62-L64

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_91.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmForm
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanSchwartzTraceFourierBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open GlobalTheory GlobalTheory.ArchFourier

theorem GlobalTheory.ArchFourier.traceDot_apply {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (x y : κ → mixedEmbedding.mixedSpace F) :
    traceDot F κ x y = Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (x ⬝ᵥ y) := by sorry
