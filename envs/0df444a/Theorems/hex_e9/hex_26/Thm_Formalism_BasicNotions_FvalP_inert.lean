-- Prove2me | Theorems.hex_e9.hex_26.Thm_Formalism_BasicNotions_FvalP_inert
-- name    : Formalism.BasicNotions.FvalP_inert
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:13.373058+00:00
-- url     : https://prove2.me/theorems/e926c782-6770-5dba-a5e4-c44868e9d4fe
-- title:
--   Basic Notions: Fval P inert
-- statement:
--   The Basic Notions construction uses the Fval P inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L205-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L205-L210

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} (L : SizeData₂ D) (j : ℕ) {p : ℕ}

theorem Formalism.BasicNotions.FvalP_inert (hg : p ∉ L.gTypes) (hc : IsResidueClassZero D p ∨ IsSg D p) (hX : (p : ℝ) ≤ L.sc.X'' D.R.n) :
    FvalP L j p = FInert D j p := by sorry
