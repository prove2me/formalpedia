-- Prove2me | Theorems.hex_ef.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_natCast_ne_zero_int
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.natCast_ne_zero_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:53.535937+00:00
-- url     : https://prove2.me/theorems/ef4b8beb-c210-5dc9-bed5-6a37aa170aeb
-- title:
--   Fr: nat Cast ne zero int
-- statement:
--   The Fr construction uses the nat Cast ne zero int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L11-L15

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.natCast_ne_zero_int (M : ℕ) (hM : M ≠ 0) : ((M : ℕ) : 𝓞 E) ≠ 0 := by sorry
