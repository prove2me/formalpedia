-- Prove2me | Theorems.hex_ef.hex_a9.Thm_GlobalTheory_Mean4O_finsum_under_add
-- name    : GlobalTheory.Mean4O.finsum_under_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:24:53.320274+00:00
-- url     : https://prove2.me/theorems/efa9ff1f-931f-538d-9256-061f43222270
-- title:
--   Mean4 O: finsum under add
-- statement:
--   The Mean4 O construction uses the finsum under add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L25-L31

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}

theorem GlobalTheory.Mean4O.finsum_under_add (σ : F →+* ℂ) {x : Y.X} (hx : IsClosed ({x} : Set Y.X)) (f g : Pts Y σ → ℝ) :
    ∑ᶠ (z : Pts Y σ) (_ : under z = x), (f z + g z) =
      (∑ᶠ (z : Pts Y σ) (_ : under z = x), f z) + ∑ᶠ (z : Pts Y σ) (_ : under z = x), g z := by sorry
