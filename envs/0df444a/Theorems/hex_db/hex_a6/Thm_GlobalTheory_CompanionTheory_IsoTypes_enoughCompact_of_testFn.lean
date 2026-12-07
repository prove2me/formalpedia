-- Prove2me | Theorems.hex_db.hex_a6.Thm_GlobalTheory_CompanionTheory_IsoTypes_enoughCompact_of_testFn
-- name    : GlobalTheory.CompanionTheory.IsoTypes.enoughCompact_of_testFn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:23:07.68337+00:00
-- url     : https://prove2.me/theorems/dba6939f-16d7-5f2f-9afc-6a527666fc69
-- title:
--   Iso Types: enough Compact of test Fn
-- statement:
--   The Iso Types construction uses the enough Compact of test Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L221-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L221-L245

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutMult
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoTypes
variable {G Γ G' L : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ] [Group G']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem GlobalTheory.CompanionTheory.IsoTypes.enoughCompact_of_testFn [IsTopologicalGroup Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {μ : Measure Γ}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {R : Γ →* (L →L[ℂ] L)} (hR : IsUnitaryRep R) (i : G →* Γ)
    (hτ : IsUnitaryRep (R.comp i)) {p : Γ → G} (hp : Continuous p) (hp1 : p 1 = 1) {X Y : Submodule ℂ L} (hXY : X ≤ Y)
    (hX : IsSubrep (R.comp i) X) (hY : IsSubrep R Y)
    (hc : ∀ f : Γ → ℂ, Continuous f → HasCompactSupport f → IsCompactOperator (repOp hY.rep μ f))
    (htest : ∀ v : X, v ≠ 0 → ∃ f : Γ → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 ∧
      (∀ g, f g ≠ 0 → ∀ x ∈ X, R g x = R (i (p g)) x) ∧ ∀ g, f g ≠ 0 → 0 < (⟪v, hX.rep (p g) v⟫_ℂ).re) :
    EnoughCompact hX.rep := by sorry
