-- Prove2me | Theorems.hex_f0.hex_61.Thm_GlobalTheory_CompanionTheory_UnipotentNormalizer_prod_ofReal_zpow
-- name    : GlobalTheory.CompanionTheory.UnipotentNormalizer.prod_ofReal_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:16:55.628032+00:00
-- url     : https://prove2.me/theorems/f06141dc-7a6d-5faf-b047-f1e271a004f7
-- title:
--   Unipotent Normalizer: prod of Real zpow
-- statement:
--   The Unipotent Normalizer construction uses the prod of Real zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralVecSmul.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralVecSmul.lean#L97-L103

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_a9.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CountingPairs
import Definitions.hex_ff.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralVecSmul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS PositivityTheory.AdelicQuotientData
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnipotentNormalizer
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem GlobalTheory.CompanionTheory.UnipotentNormalizer.prod_ofReal_zpow {ι : Type} (s : Finset ι) {q : ℝ} (hq : 0 < q) (e : ι → ℤ) :
    ∏ p ∈ s, ENNReal.ofReal (q ^ e p) = ENNReal.ofReal (q ^ ∑ p ∈ s, e p) := by sorry
