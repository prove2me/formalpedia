-- Prove2me | Theorems.hex_f6.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_cs_factor
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cs_factor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:03:13.101504+00:00
-- url     : https://prove2.me/theorems/f620fec7-b50f-5b07-ab3a-db7d334ef62d
-- title:
--   Trace Integrality: cs factor
-- statement:
--   The Trace Integrality construction uses the cs factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L26-L35

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
variable {ι : Type} [Fintype ι]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cs_factor (Q : Matrix ι ι ℂ) (s : ℂ) (hs : ‖s‖ = 1) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (s • (Qᴴ * Q)) *ᵥ b‖ ^ 2 ≤
      ‖star a ⬝ᵥ (s • (Qᴴ * Q)) *ᵥ a‖ * ‖star b ⬝ᵥ (s • (Qᴴ * Q)) *ᵥ b‖ := by sorry
