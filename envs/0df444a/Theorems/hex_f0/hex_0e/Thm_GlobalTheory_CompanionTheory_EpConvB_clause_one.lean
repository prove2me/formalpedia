-- Prove2me | Theorems.hex_f0.hex_0e.Thm_GlobalTheory_CompanionTheory_EpConvB_clause_one
-- name    : GlobalTheory.CompanionTheory.EpConvB.clause_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:43:07.552999+00:00
-- url     : https://prove2.me/theorems/f00e1a2f-d9d3-4d7a-8045-e1076f08ead6
-- title:
--   Ep Conv B: clause one
-- statement:
--   The Ep Conv B construction uses the clause one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L506-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L506-L536

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpConvB.clause_one {Ψ : (ι → 𝔸[K]) → ℂ} (hΨ : Ψ ∈ GJMatrix.schwartzBruhatPi K ι) (i₀ : ι) (a b : ℝ)
    (C : Set (GL ι 𝔸[K])) (ha : 1 < a) (hC : IsCompact C) :
    ∃ f : IdeleGroup K → ℝ, Integrable f (ideleMeasure K) ∧ ∀ x : ℝ, a ≤ x → x ≤ b → ∀ m ∈ C,
      ∀ t : IdeleGroup K,
        ‖Ψ ((t : 𝔸[K]) • ((m : Matrix ι ι 𝔸[K]) *ᵥ Pi.single i₀ 1))‖ *
          (ideleModule K t : ℝ) ^ x ≤ f t := by sorry
