-- Prove2me | Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
-- name    : Formalism.IndefR.Fin.factPrincipalDatum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:29.25722+00:00
-- url     : https://prove2.me/theorems/dbb7082e-ecd6-52c6-832f-2072aaa2fa33
-- title:
--   Fin: fact Principal Datum
-- statement:
--   The Fin construction uses the fact Principal Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FactPrincipalDatum.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FactPrincipalDatum.lean#L23-L24

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField FractionalIdeal
open Formalism Formalism.IndefR Formalism.IndefR.Fin

theorem Formalism.IndefR.Fin.factPrincipalDatum : Formalism.BasicNotions.FactPrincipalDatum := by sorry
