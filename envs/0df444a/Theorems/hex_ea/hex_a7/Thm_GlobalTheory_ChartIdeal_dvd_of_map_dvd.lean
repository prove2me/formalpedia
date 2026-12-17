-- Prove2me | Theorems.hex_ea.hex_a7.Thm_GlobalTheory_ChartIdeal_dvd_of_map_dvd
-- name    : GlobalTheory.ChartIdeal.dvd_of_map_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:28:17.966678+00:00
-- url     : https://prove2.me/theorems/eaa7fd17-07e6-58d1-94a2-9a77c9e1f5c5
-- title:
--   Chart Ideal: dvd of map dvd
-- statement:
--   The Chart Ideal construction uses the dvd of map dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdlAlongEqSpanMonomial.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdlAlongEqSpanMonomial.lean#L25-L42

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinePolarisedMonomialPeriodsMonomialData
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Definitions.hex_74.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongEqSpanMonomial
import Theorems.hex_c3.hex_db.Thm_GlobalTheory_AssocDescent_dvd_of_map_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartIdeal

theorem GlobalTheory.ChartIdeal.dvd_of_map_dvd {R R' : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing R'] [IsDomain R']
    (ρ : R →+* R') (hρ : Function.Injective ρ) (hi : ρ.IsIntegral) {f x : R} (hf : f ≠ 0) (h : ρ f ∣ ρ x) : f ∣ x := by sorry
