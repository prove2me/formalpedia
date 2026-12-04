-- Prove2me | Theorems.hex_ec.hex_83.Thm_Formalism_L2_DIV_ofRecord_hB
-- name    : Formalism.L2.DIV.ofRecord_hB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:23.455149+00:00
-- url     : https://prove2.me/theorems/ec83cd58-fbc9-56bf-a255-35fcbae1b7ad
-- title:
--   DIV: of Record h B
-- statement:
--   The DIV construction uses the of Record h B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLemmas.lean#L869-L882
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLemmas.lean#L869-L882

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh

theorem Formalism.L2.DIV.ofRecord_hB (hDel : D.s.Del = (Del : ℚ)) (C : ℝ) (u : D.what₂.Word) (j : ℕ) :
    DV.SZbK D L C u j = (ofRecord D L Del h0).hB C (letterOf D L Del h0 u) j +
      C * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * (D.host.d : ℝ) ^ C := by sorry
