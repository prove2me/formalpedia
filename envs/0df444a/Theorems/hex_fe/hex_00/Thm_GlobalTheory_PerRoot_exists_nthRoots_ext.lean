-- Prove2me | Theorems.hex_fe.hex_00.Thm_GlobalTheory_PerRoot_exists_nthRoots_ext
-- name    : GlobalTheory.PerRoot.exists_nthRoots_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:06:03.428484+00:00
-- url     : https://prove2.me/theorems/fe003d32-4251-5841-bc43-09023a3de7f0
-- title:
--   Per Root: exists nth Roots ext
-- statement:
--   The Per Root construction uses the exists nth Roots ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootsOfPeriods.lean#L38-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootsOfPeriods.lean#L38-L69

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_90.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueNthRoots
import Definitions.hex_83.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosCombinationSmoothConeSymmIntForm
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_db.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootsOfPeriods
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PerRoot
open IsDedekindDomain Polynomial

theorem GlobalTheory.PerRoot.exists_nthRoots_ext (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CharZero V] {I : Type} [Fintype I] (a : I → V) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (_ : IsAdicComplete (maximalIdeal W) W) (f : V →+* W) (s : I → W),
      Function.Injective f ∧ f.Finite ∧ IsLocalHom f ∧ ∀ k, s k ^ n = f (a k) := by sorry
