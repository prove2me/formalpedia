-- Prove2me | Theorems.hex_f2.hex_a7.Thm_Formalism_L2_Col_ocbS_charP
-- name    : Formalism.L2.Col.ocbS_charP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:56.741643+00:00
-- url     : https://prove2.me/theorems/f2a71e59-cc60-566a-bf81-9f6d190abe46
-- title:
--   Col: ocb S char P
-- statement:
--   The Col construction uses the ocb S char P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L34-L35

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ocbS_charP (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hp : q.Prime) : CharP (𝓞 E ⧸ P.asIdeal) q := by sorry
