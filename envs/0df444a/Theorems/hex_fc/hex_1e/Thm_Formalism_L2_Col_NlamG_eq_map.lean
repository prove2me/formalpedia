-- Prove2me | Theorems.hex_fc.hex_1e.Thm_Formalism_L2_Col_NlamG_eq_map
-- name    : Formalism.L2.Col.NlamG_eq_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:25:52.985075+00:00
-- url     : https://prove2.me/theorems/fc1ed9ea-c588-5b53-9a13-c3847cce0037
-- title:
--   Col: Nlam G eq map
-- statement:
--   The Col construction uses the Nlam G eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L392-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L392-L399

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

theorem Formalism.L2.Col.NlamG_eq_map (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) :
    NlamG W Ch u w = (MramL W Ch u).map ((TUmR W Ch u w).restrictScalars (𝓞 X.K)) := by sorry
