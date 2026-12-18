-- Prove2me | Theorems.hex_f0.hex_80.Thm_GlobalTheory_GroupBplus_Closed_isOmega_zero_of_isUnit
-- name    : GlobalTheory.GroupBplus.Closed.isOmega_zero_of_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:23:44.469661+00:00
-- url     : https://prove2.me/theorems/f080399d-fb86-5fad-b865-f67d1cb38fef
-- title:
--   Closed: is Omega zero of is Unit
-- statement:
--   The Closed construction uses the is Omega zero of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaTrivialOfPUnit.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaTrivialOfPUnit.lean#L19-L38

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_bc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaTrivialOfPUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed

theorem GlobalTheory.GroupBplus.Closed.isOmega_zero_of_isUnit {O : Type} [CommRing O] {p : ℕ} [Fact p.Prime] {A : Over (Sp O)} [GrpObj A]
    {G : PDivGroup p O} (θ : TorsionMap A G) (hp : IsUnit (p : O)) : Subsingleton G.omega ∧ θ.IsOmega 0 := by sorry
