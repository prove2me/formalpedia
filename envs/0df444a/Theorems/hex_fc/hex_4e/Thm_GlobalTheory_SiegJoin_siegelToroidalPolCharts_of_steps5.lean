-- Prove2me | Theorems.hex_fc.hex_4e.Thm_GlobalTheory_SiegJoin_siegelToroidalPolCharts_of_steps5
-- name    : GlobalTheory.SiegJoin.siegelToroidalPolCharts_of_steps5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:14:54.117304+00:00
-- url     : https://prove2.me/theorems/fc4e9f2b-7a01-5553-9f1a-0dbeea768a29
-- title:
--   Sieg Join: siegel Toroidal Pol Charts of steps5
-- statement:
--   The Sieg Join construction uses the siegel Toroidal Pol Charts of steps5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelToroidalPolChartsOfSteps5.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelToroidalPolChartsOfSteps5.lean#L18-L48

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureModuliFibreOfMonomialPeriodPreChartStatement
import Definitions.hex_c3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundlePowerIsoMinimalSiegelCompactificationStatement
import Definitions.hex_99.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGloballyGeneratedAmplePowerToroidalPullbacStatement
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_ea.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPolarisedChartOfMonomialPreChartSemiAbelianExStatement
import Definitions.hex_88.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalPolChartsOfSteps5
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section

theorem GlobalTheory.SiegJoin.siegelToroidalPolCharts_of_steps5
    (hF : ∀ g n : ℕ, 1 ≤ g → 3 ≤ n → Odd n → Nonempty (SFam g n (zetaAway n))) (hMin : GlobalTheory.SiegJoin.MinSt5)
    (hPoin : GlobalTheory.Poinc.PoinSt) (hChart : GlobalTheory.SiegJoin.ChartSt5) (hDesc : GlobalTheory.SiegJoin.DescSt5) :
    GlobalTheory.Published.SiegelToroidalPolCharts := by sorry
