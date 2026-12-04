-- Prove2me | Theorems.hex_f3.hex_f1.Thm_Formalism_L2_Col_scaled_ramified_le_span
-- name    : Formalism.L2.Col.scaled_ramified_le_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:26:28.019859+00:00
-- url     : https://prove2.me/theorems/f3f19aeb-08b6-5e8c-b46d-ba9ddc462142
-- title:
--   Col: scaled ramified le span
-- statement:
--   The Col construction uses the scaled ramified le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L375-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L375-L378

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.scaled_ramified_le_span (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) :
    scaledRamifiedLattice W Ch u w ≤ (MramV W Ch u).restrictScalars (𝓞 X.K) := by sorry
