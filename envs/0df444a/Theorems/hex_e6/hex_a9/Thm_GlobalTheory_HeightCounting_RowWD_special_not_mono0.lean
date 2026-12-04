-- Prove2me | Theorems.hex_e6.hex_a9.Thm_GlobalTheory_HeightCounting_RowWD_special_not_mono0
-- name    : GlobalTheory.HeightCounting.RowWD.special_not_mono0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:22.297627+00:00
-- url     : https://prove2.me/theorems/e6a9983c-8224-5cdf-8a17-6e2f0f6f558f
-- title:
--   Row WD: special not mono0
-- statement:
--   The Row WD construction uses the special not mono0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L45-L46

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_b2.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpecialNotMono0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.L2.Host GlobalTheory.WeilDeligne

theorem GlobalTheory.HeightCounting.RowWD.special_not_mono0 (D : D7) (σ w) : ¬ ((RowWD.special D).par σ w).mono0 := by sorry
