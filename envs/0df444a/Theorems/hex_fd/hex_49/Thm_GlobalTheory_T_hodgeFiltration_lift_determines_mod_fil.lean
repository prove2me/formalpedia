-- Prove2me | Theorems.hex_fd.hex_49.Thm_GlobalTheory_T_hodgeFiltration_lift_determines_mod_fil
-- name    : GlobalTheory.T.hodgeFiltration_lift_determines_mod_fil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:47:29.354596+00:00
-- url     : https://prove2.me/theorems/fd4956af-af30-5be1-bc7e-bf5aa97bdbf1
-- title:
--   T: hodge Filtration lift determines mod fil
-- statement:
--   The T construction uses the hodge Filtration lift determines mod fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftDeterminesModFilStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftDeterminesModFilStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationLiftDeterminesModFil
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_0f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationLiftDeterminesModFilStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodgeFiltration_lift_determines_mod_fil : ∀ (k : Type) [Field k] (A₀ : Over (Sp k)) [GrpObj A₀] (A' : Over (Sp (DualNumber k))) [GrpObj A'] (i : A₀.left ⟶ A'.left) (h : IsGrpPullback A₀ A' (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) i), IsAbelianScheme A' → ∀ x ∈ Fil A₀, ∀ y y' : HdR A₀, IsFilLift h x y → (IsFilLift h x y' ↔ y' - y ∈ Fil A₀) := by sorry
