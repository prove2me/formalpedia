-- Prove2me | Theorems.hex_f0.hex_ea.Thm_Formalism_MainNotions_DIV_Inh_boxM_compact
-- name    : Formalism.MainNotions.DIV.Inh.boxM_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:55.243115+00:00
-- url     : https://prove2.me/theorems/f0eae3a0-c732-469e-bfbe-214acd79e4b0
-- title:
--   Inh: box M compact
-- statement:
--   The Inh construction uses the box M compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L680-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L680-L681

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
variable {p q : ℕ}

theorem Formalism.MainNotions.DIV.Inh.boxM_compact : IsCompact (boxM p q) := by sorry
