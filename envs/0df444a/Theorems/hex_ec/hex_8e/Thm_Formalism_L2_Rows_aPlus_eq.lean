-- Prove2me | Theorems.hex_ec.hex_8e.Thm_Formalism_L2_Rows_aPlus_eq
-- name    : Formalism.L2.Rows.aPlus_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:15:03.106288+00:00
-- url     : https://prove2.me/theorems/ec8ee81a-4318-5204-ba88-3468f0332342
-- title:
--   Rows: a Plus eq
-- statement:
--   The Rows construction uses the a Plus eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L111-L123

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

theorem Formalism.L2.Rows.aPlus_eq (D : D7) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ D.R.m) (τ : D.what₂.Tau) (i : ℕ) :
    aPlus D j τ i = DV.aPlusQ D j τ i := by sorry
