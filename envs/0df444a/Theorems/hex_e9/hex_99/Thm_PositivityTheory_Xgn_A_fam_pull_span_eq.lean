-- Prove2me | Theorems.hex_e9.hex_99.Thm_PositivityTheory_Xgn_A_fam_pull_span_eq
-- name    : PositivityTheory.Xgn.A_fam_pull.span_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:15:09.135401+00:00
-- url     : https://prove2.me/theorems/e99915ad-ff16-4827-9ce5-f7877d0f9722
-- title:
--   A fam pull: span eq
-- statement:
--   The A fam pull construction uses the span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XFamPull.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XFamPull.lean#L111-L116

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodnessStatement
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_8c.hex_97.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestFactsBaseChange
import Definitions.hex_9e.hex_50.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_pull_exists
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_4a.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFamPull
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_mem_spanOver_of_mem
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_smul_mem_spanOver
import Theorems.hex_72.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_pow_mul_mem
import Theorems.hex_a7.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Num_SpanExact_smul_mem_spanOver
import Theorems.hex_a1.hex_ff.Thm_PositivityTheory_Xgn_A_pull_exists_pow_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_fam_pull
open ReciprocityTheory.ChartRestriction.G.Geo (div_mem_chartRing)
open PositivityTheory.Xgn.A_pull_line (comb)
open PositivityTheory.Xgn.A_pull_exists (pow_mul_mem)
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC (smul_mem_spanOver mem_spanOver_of_mem)

theorem PositivityTheory.Xgn.A_fam_pull.span_eq {O Ω V : Type} [CommRing O] [Field Ω] [Algebra O Ω] [AddCommGroup V] [Module Ω V]
    (R : Subalgebra O Ω) (L L' : AddSubgroup V) (h : L = L') (f : V → V) (hf : ∀ v, f v = v) :
    AddSubgroup.closure {v | ∃ a ∈ R, ∃ e ∈ L, v = a • e} = spanOver R (f '' (L' : Set V)) := by sorry
