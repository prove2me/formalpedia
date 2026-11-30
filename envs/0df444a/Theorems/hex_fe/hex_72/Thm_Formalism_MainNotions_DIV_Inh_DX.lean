-- Prove2me | Theorems.hex_fe.hex_72.Thm_Formalism_MainNotions_DIV_Inh_DX
-- name    : Formalism.MainNotions.DIV.Inh.DX
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:07:03.144121+00:00
-- url     : https://prove2.me/theorems/fe726570-80aa-400c-b842-d60f91d83a85
-- title:
--   Inh: DX
-- statement:
--   The Inh construction uses the DX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L369-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L369-L376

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
open MvPolynomial
variable {p q r s : ℕ}

theorem Formalism.MainNotions.DIV.Inh.DX (l l' : Ln p q r s) : Dm l * Xm l' = Xm l' * Dm l + if l = l' then 1 else 0 := by sorry
