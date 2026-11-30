-- Prove2me | Theorems.hex_f9.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Small_GlobDecay_mem_ptsOver_of_mem_mcPts
-- name    : GlobalTheory.CompanionTheory.Ar.Small.GlobDecay.mem_ptsOver_of_mem_mcPts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:54:24.036273+00:00
-- url     : https://prove2.me/theorems/f9589eff-72d3-56a5-97fc-3d848c1d1fe3
-- title:
--   Glob Decay: mem pts Over of mem mc Pts
-- statement:
--   The Glob Decay construction uses the mem pts Over of mem mc Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalMultihomogQuotientExists.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalMultihomogQuotientExists.lean#L12-L18

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_9a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MetricQuotientOfMultihomogPairStatement
import Definitions.hex_b0.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousValueWellDefinedStatement
import Definitions.hex_0a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalMultihomogQuotientExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.GlobDecay

theorem GlobalTheory.CompanionTheory.Ar.Small.GlobDecay.mem_ptsOver_of_mem_mcPts {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) : z ∈ ptsOver ℂ P := by sorry
