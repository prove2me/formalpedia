-- Prove2me | Theorems.hex_ec.hex_44.Thm_GlobalTheory_TorRef_BalancedTrait_smul_left
-- name    : GlobalTheory.TorRef.BalancedTrait.smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:44:09.422411+00:00
-- url     : https://prove2.me/theorems/ec44eee1-c0b5-5801-a234-1c0ee87f3699
-- title:
--   Balanced Trait: smul left
-- statement:
--   The Balanced Trait construction uses the smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalOrderBoundaryFormEq.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalOrderBoundaryFormEq.lean#L35-L61

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_99.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalOrderBoundaryFormEq
import Theorems.hex_40.hex_53.Thm_GlobalTheory_AddLaw_Proportional_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.BalancedTrait

theorem GlobalTheory.TorRef.BalancedTrait.smul_left {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {O : Type} [Ring O] [StarRing O]
    (Dg : DegPre R) [Module O Dg.X] (ρ : Dg.OAct O) {W : Type} [CommRing W] [IsDomain W] {ϖ : W}
    (hϖ : Irreducible ϖ) (f : R →+* W) (be : LinearMap.BilinForm ℤ Dg.X) (hs : ∀ y z, be y z = be z y)
    (hF : FormAt Dg f ϖ be) (x : O) (y z : Dg.X) : be (x • y) z = be y (star x • z) := by sorry
