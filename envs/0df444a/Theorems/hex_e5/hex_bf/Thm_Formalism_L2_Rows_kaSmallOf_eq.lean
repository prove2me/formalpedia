-- Prove2me | Theorems.hex_e5.hex_bf.Thm_Formalism_L2_Rows_kaSmallOf_eq
-- name    : Formalism.L2.Rows.kaSmallOf_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:15:14.130304+00:00
-- url     : https://prove2.me/theorems/e5bf23b6-dd25-558c-8380-d372cb9c1244
-- title:
--   Rows: ka Small Of eq
-- statement:
--   The Rows construction uses the ka Small Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L125-L130

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host

theorem Formalism.L2.Rows.kaSmallOf_eq (D : D7) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ D.R.m) (τ : D.what₂.Tau) (c : ℕ) :
    kaSmallOf D j τ c = -DV.aMinusQ D j τ c := by sorry
