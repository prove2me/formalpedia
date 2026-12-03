-- Prove2me | Theorems.hex_de.hex_cd.Thm_Formalism_L2_Col_exists_g_mem
-- name    : Formalism.L2.Col.exists_g_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:04.768165+00:00
-- url     : https://prove2.me/theorems/decd3380-f34e-5c4f-ba77-5bd1d8c3ef16
-- title:
--   Col: exists g mem
-- statement:
--   The Col construction uses the exists g mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1869-L1881
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1869-L1881

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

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
open Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.exists_g_mem (hPr : Pr.Ok) (w : Pr.vGs) : ∃ i, (Pr.g i : 𝓞 X.E) ∈ w.1.asIdeal := by sorry
