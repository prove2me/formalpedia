-- Prove2me | Theorems.hex_f2.hex_c4.Thm_GlobalTheory_TorRef_associated_pow_of_map
-- name    : GlobalTheory.TorRef.associated_pow_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:45.242595+00:00
-- url     : https://prove2.me/theorems/f2c4f46b-11a9-5fe0-9f33-8c7c41ee1724
-- title:
--   Tor Ref: associated pow of map
-- statement:
--   The Tor Ref construction uses the associated pow of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalRegularFnOrdinary.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalRegularFnOrdinary.lean#L17-L32

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_84.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivityStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFormsRegularInConeStatement
import Definitions.hex_a5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeExistenceAtPointStatement
import Definitions.hex_a9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimZeroStalkTrivialPeriodStatement
import Definitions.hex_ae.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularGermRepresentativeStatement
import Definitions.hex_b2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalRegularFnOrdinary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.associated_pow_of_map {W W' : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CommRing W']
    [IsDomain W'] [IsDiscreteValuationRing W'] (ι : W →+* W') {ϖ : W} (hϖ : Irreducible ϖ) (hι : Irreducible (ι ϖ))
    {x : W} {n : ℕ} (h : Associated (ι x) (ι ϖ ^ n)) : Associated x (ϖ ^ n) := by sorry
