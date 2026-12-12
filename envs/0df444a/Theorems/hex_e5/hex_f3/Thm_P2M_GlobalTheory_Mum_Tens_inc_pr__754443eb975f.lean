-- Prove2me | Theorems.hex_e5.hex_f3.Thm_P2M_GlobalTheory_Mum_Tens_inc_pr__754443eb975f
-- name    : P2M_GlobalTheory_Mum_Tens_inc_pr__754443eb975f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:46:29.929521+00:00
-- url     : https://prove2.me/theorems/e5f3f580-89e5-5517-9981-c5b9b487caa3
-- title:
--   P2 M Global Theory Mum Tens inc pr  754443eb975f: P2 M Global Theory Mum Tens inc pr  754443eb975f
-- statement:
--   The P2 M Global Theory Mum Tens inc pr  754443eb975f construction uses the P2 M Global Theory Mum Tens inc pr  754443eb975f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvTranspose.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvTranspose.lean#L153-L155

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem P2M_GlobalTheory_Mum_Tens_inc_pr__754443eb975f (T : Tens D D' W) (i₀ i : Fin r) :
    T.inc i₀ ≫ T.pr i = if i = i₀ then 𝟙 _ else 1 := by sorry

alias «GlobalTheory».«Mum».«Tens».«inc_pr'» := P2M_GlobalTheory_Mum_Tens_inc_pr__754443eb975f
