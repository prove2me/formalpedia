-- Prove2me | Theorems.hex_e0.hex_14.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_coeff_step
-- name    : Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.coeff_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:32:54.92779+00:00
-- url     : https://prove2.me/theorems/e0148249-7f56-4c02-bcf6-311df0b73fe5
-- title:
--   Torsion Kernel Sum Lemmas: coeff step
-- statement:
--   The Torsion Kernel Sum Lemmas construction uses the coeff step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L89-L92

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.coeff_step (ℓ : O) (p : PowerSeries O) (i : ℕ) :
    coeff i p = coeff (i + 1) ((X - C ℓ) * p) + ℓ * coeff (i + 1) p := by sorry
