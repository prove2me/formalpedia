-- Prove2me | Theorems.hex_e7.hex_c4.Thm_UpperTheory_V_Af_Nf_memK
-- name    : UpperTheory.V.Af.Nf.memK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:00:39.411535+00:00
-- url     : https://prove2.me/theorems/e7c4c833-33fe-5fd8-b71d-ffd45585bd52
-- title:
--   Nf: mem K
-- statement:
--   The Nf construction uses the mem K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/MemMirabIff.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/NewformCoefficients/MemMirabIff.lean#L9-L32

import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_c7.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_MemMirabIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open NumberField GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.V.Sd

theorem UpperTheory.V.Af.Nf.memK :
    UpperTheory.V.Af.Nf.MemK := by sorry
