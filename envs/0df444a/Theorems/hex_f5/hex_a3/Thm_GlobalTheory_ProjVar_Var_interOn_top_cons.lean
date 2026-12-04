-- Prove2me | Theorems.hex_f5.hex_a3.Thm_GlobalTheory_ProjVar_Var_interOn_top_cons
-- name    : GlobalTheory.ProjVar.Var.interOn_top_cons
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:04:16.4535+00:00
-- url     : https://prove2.me/theorems/f5a3b9c7-9ef5-5384-90ca-e86f63a6751a
-- title:
--   Var: inter On top cons
-- statement:
--   The Var construction uses the inter On top cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L243-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L243-L250

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}

theorem GlobalTheory.ProjVar.Var.interOn_top_cons {A : Y.Dv} (f : Y.H0 A) (hf : (f : Y.Fn) ≠ 0) {d : ℕ} (Δ : Fin d → Y.Dv) :
    Y.interOn ⊤ (Fin.cons A Δ : Fin (d + 1) → Y.Dv) =
      interNumSub F (ThickeningDetermines.secIdeal (isLB_toLB A) (sec f)) fun i => Y.lb (Δ i) := by sorry
