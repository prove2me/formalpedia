-- Prove2me | Theorems.hex_ee.hex_76.Thm_Formalism_L2_Col_seenC_of_one
-- name    : Formalism.L2.Col.seenC_of_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:06.545328+00:00
-- url     : https://prove2.me/theorems/ee763328-f04a-5287-980d-28159ff0b376
-- title:
--   Col: seen C of one
-- statement:
--   The Col construction uses the seen C of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L161-L165

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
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
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.seenC_of_one (hPr : Pr.Ok) {u : Pr.Word} {w : HeightOneSpectrum (𝓞 X.K)} {τ : X.Tau}
    (h : pullW τ w ∈ Pr.vT u) : seenC Pr u w := by sorry
