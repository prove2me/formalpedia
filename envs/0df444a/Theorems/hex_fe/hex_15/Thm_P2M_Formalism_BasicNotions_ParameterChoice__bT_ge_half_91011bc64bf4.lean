-- Prove2me | Theorems.hex_fe.hex_15.Thm_P2M_Formalism_BasicNotions_ParameterChoice__bT_ge_half_91011bc64bf4
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__bT_ge_half_91011bc64bf4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:24:56.067053+00:00
-- url     : https://prove2.me/theorems/fe155d10-d999-533c-ab63-b78ffb51b56a
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  b T ge half 91011bc64bf4: P2 M Formalism Basic Notions Parameter Choice  b T ge half 91011bc64bf4
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  b T ge half 91011bc64bf4 construction uses the P2 M Formalism Basic Notions Parameter Choice  b T ge half 91011bc64bf4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams.lean#L300-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams.lean#L300-L312

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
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
open NumberField
open LevelStarExponents
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_BasicNotions_ParameterChoice__bT_ge_half_91011bc64bf4 (P : ParameterChoice' D L) (τ : D.what₂.Tau) (t : D.host.TT) (hm : 0 < D.R.m)
    (ht : (D.eTau τ : D.R.GG) = D.R.tau1 t) :
    (((D.hc τ).b ⟨0, hm⟩ : ℚ) : ℝ) / 2 ≤ (L.bT t : ℝ) := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«bT_ge_half» := P2M_Formalism_BasicNotions_ParameterChoice__bT_ge_half_91011bc64bf4
