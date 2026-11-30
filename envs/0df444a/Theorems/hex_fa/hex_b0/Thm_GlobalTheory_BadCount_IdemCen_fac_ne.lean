-- Prove2me | Theorems.hex_fa.hex_b0.Thm_GlobalTheory_BadCount_IdemCen_fac_ne
-- name    : GlobalTheory.BadCount.IdemCen.fac_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:39:11.347967+00:00
-- url     : https://prove2.me/theorems/fab01c42-82f9-47d4-8a5a-70554584c2aa
-- title:
--   Idem Cen: fac ne
-- statement:
--   The Idem Cen construction uses the fac ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadEltIdemCentral.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadEltIdemCentral.lean#L24-L25

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Definitions.hex_58.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.IdemCen
variable (D : D7)
attribute [local instance] GlobalTheory.BadCount.IdemCen.neZeroTypePrime
variable {D}

theorem GlobalTheory.BadCount.IdemCen.fac_ne (k : Fin 2) (t : Tup D k) (kv : Σ k : Fin 2, D.nd.PlG k) (h : kv.1 ≠ k) : fac D k t kv = 1 := by sorry
