-- Prove2me | Theorems.hex_dd.hex_bd.Thm_GlobalTheory_TChart_Taut_exists_family
-- name    : GlobalTheory.TChart.Taut.exists_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T05:26:23.351643+00:00
-- url     : https://prove2.me/theorems/ddbd1d65-1d1d-5328-b1fb-64ed68045d3c
-- title:
--   Taut: exists family
-- statement:
--   The Taut construction uses the exists family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordFamily.lean#L55-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordFamily.lean#L55-L86

import Mathlib
import Definitions.hex_5a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XMemNonZeroDivisors
import Definitions.hex_51.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
import Definitions.hex_25.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbLocusIffOfMonomialTau
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NTorsionRationalCanonicalFamilyDividedDataStatement
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalMumfordFamilyMonomialPeriodsStatement
import Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorUniformisedGroupsBaseChange
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFamily
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_35.hex_aa.Thm_GlobalTheory_CompanionTheory_Ultra_exists_family
import Theorems.hex_20.hex_08.Thm_GlobalTheory_FamWtZero_exists_family
import Theorems.hex_82.hex_6e.Thm_GlobalTheory_GeneratorLaw_Rep_exists_family
import Theorems.hex_04.hex_e6.Thm_GlobalTheory_Mean4O_TieArOn_exists_family
import Theorems.hex_ee.hex_47.Thm_GlobalTheory_StabFlat_exists_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart GlobalTheory.Mum
open GlobalTheory GlobalTheory.TChart

theorem GlobalTheory.TChart.Taut.exists_family : ∀ (g n : ℕ) (φ : InvFun ℤ), 3 ≤ n → Odd n → ∀ C : Taut (zetaAway n) g n φ, ∃ (G₁ : Over (Sp C.R)) (_ : GrpObj G₁) (_ : IsCommMonObj G₁) (P : LB (G2 G₁).left), IsMumPol C.Q G₁ P ∧ GlobalTheory.Mum.CanonOn C.Q (PrimeSpectrum.basicOpen (∏ k, C.t k)) G₁ P ∧ (∀ p : Sp C.R, p ∈ abLocus G₁ ↔ ∏ k, C.t k ∉ p.asIdeal) ∧ TorsRat G₁ n := by sorry
