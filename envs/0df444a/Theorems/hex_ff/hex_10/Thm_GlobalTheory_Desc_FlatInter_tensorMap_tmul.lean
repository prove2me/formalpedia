-- Prove2me | Theorems.hex_ff.hex_10.Thm_GlobalTheory_Desc_FlatInter_tensorMap_tmul
-- name    : GlobalTheory.Desc.FlatInter.tensorMap_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:22.365061+00:00
-- url     : https://prove2.me/theorems/ff10c882-059f-5e7c-975d-1edf5c33aad6
-- title:
--   Flat Inter: tensor Map tmul
-- statement:
--   The Flat Inter construction uses the tensor Map tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanIInterSubmodulesOfFlatBaseChange.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanIInterSubmodulesOfFlatBaseChange.lean#L60-L62

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_6b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanIInterSubmodulesOfFlatBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.FlatInter

theorem GlobalTheory.Desc.FlatInter.tensorMap_tmul {R R₁ K L : Type} [CommRing R] [CommRing R₁] [CommRing K] [CommRing L] [Algebra R R₁]
    [Algebra R K] (θ : K →+* L) (c : R₁ →+* L) (hc : ∀ a : R, θ (algebraMap R K a) = c (algebraMap R R₁ a))
    (u : K) (r : R₁) : tensorMap θ c hc (u ⊗ₜ[R] r) = c r * θ u := by sorry
