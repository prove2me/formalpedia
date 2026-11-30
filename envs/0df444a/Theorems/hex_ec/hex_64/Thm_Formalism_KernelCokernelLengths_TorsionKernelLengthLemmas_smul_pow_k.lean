-- Prove2me | Theorems.hex_ec.hex_64.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_smul_pow_k
-- name    : Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.smul_pow_k
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:02.02392+00:00
-- url     : https://prove2.me/theorems/ec645929-3312-592c-8dc7-9992acbb031f
-- title:
--   Torsion Kernel Length Lemmas: smul pow k
-- statement:
--   The Torsion Kernel Length Lemmas construction uses the smul pow k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L73-L74

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_3b.hex_8c.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
open PowerSeries
variable {O : Type} [CommRing O] (ℓ : O) (n k : ℕ)

theorem Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.smul_pow_k (b : PowerSeries O ⧸ J ℓ n k) : ℓ ^ k • b = 0 := by sorry
