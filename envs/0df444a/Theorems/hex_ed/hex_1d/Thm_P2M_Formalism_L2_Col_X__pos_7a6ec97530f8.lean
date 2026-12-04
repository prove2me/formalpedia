-- Prove2me | Theorems.hex_ed.hex_1d.Thm_P2M_Formalism_L2_Col_X__pos_7a6ec97530f8
-- name    : P2M_Formalism_L2_Col_X__pos_7a6ec97530f8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:03:27.001601+00:00
-- url     : https://prove2.me/theorems/ed1d3a07-a36e-54a6-89fe-2ab48b028189
-- title:
--   P2 M Formalism L2 Col X  pos 7a6ec97530f8: P2 M Formalism L2 Col X  pos 7a6ec97530f8
-- statement:
--   The P2 M Formalism L2 Col X  pos 7a6ec97530f8 construction uses the P2 M Formalism L2 Col X  pos 7a6ec97530f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L346-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L346-L350

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)

theorem P2M_Formalism_L2_Col_X__pos_7a6ec97530f8 (R : Ranks) : 0 < R.N R.m - 1 := by sorry

alias «Formalism».«L2».«Col».«X'_pos» := P2M_Formalism_L2_Col_X__pos_7a6ec97530f8
