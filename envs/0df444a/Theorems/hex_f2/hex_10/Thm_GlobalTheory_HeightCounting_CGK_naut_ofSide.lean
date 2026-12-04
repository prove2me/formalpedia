-- Prove2me | Theorems.hex_f2.hex_10.Thm_GlobalTheory_HeightCounting_CGK_naut_ofSide
-- name    : GlobalTheory.HeightCounting.CGK.naut_ofSide
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:15.345158+00:00
-- url     : https://prove2.me/theorems/f210a431-0058-5975-a52d-bbddd4fc9384
-- title:
--   CGK: naut of Side
-- statement:
--   The CGK construction uses the naut of Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L13-L19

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

theorem GlobalTheory.HeightCounting.CGK.naut_ofSide {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (A : NAut N)
    (hE : IsEmpty N.Loc) : (CGK.ofSide A).naut hE = A := by sorry
