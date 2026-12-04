-- Prove2me | Theorems.hex_ff.hex_4e.Thm_Formalism_L2_Col_card_VVTc
-- name    : Formalism.L2.Col.card_VVTc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:29:25.228151+00:00
-- url     : https://prove2.me/theorems/ff4e5e73-3f67-5cb7-a05f-c5c218cfa34e
-- title:
--   Col: card VVTc
-- statement:
--   The Col construction uses the card VVTc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L302-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L302-L314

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
variable [Nonempty X.Tau]
variable {R : Ranks} (W : Wts X Pr.Word R)

theorem Formalism.L2.Col.card_VVTc (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) :
    (VVTc W u w).card = (topsP W u w).card := by sorry
