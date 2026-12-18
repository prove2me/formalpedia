-- Prove2me | Theorems.hex_e2.hex_d7.Thm_GlobalTheory_CuspSpan_exists_mem_span
-- name    : GlobalTheory.CuspSpan.exists_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:57:01.894132+00:00
-- url     : https://prove2.me/theorems/e2d7b0e8-d130-5af4-b094-9e1c7b312ffa
-- title:
--   Cusp Span: exists mem span
-- statement:
--   The Cusp Span construction uses the exists mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CuspSpan.lean#L50-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CuspSpan.lean#L50-L139

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightInvertiblePair
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_48.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonempty
import Definitions.hex_e5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnectedStatement
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLinearlyDisjointSpan
import Definitions.hex_cf.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_CuspFormWeightReduction
import Definitions.hex_b2.hex_ff.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicReductionSpan
import Definitions.hex_07.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_VanishingSectionsToroidalFlagIndependent
import Definitions.hex_d3.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_UnfoldingComponentLinearIndependence
import Definitions.hex_25.hex_16.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CuspSpan
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open Filter Topology
open GlobalTheory GlobalTheory.CuspSpan

theorem GlobalTheory.CuspSpan.exists_mem_span (hP : Hypotheses2) {D : D7} {T : Core D} {j : ℕ} {Y : Deep T j} {e : ℕ} {o : ℝ}
    (hG : Y.Good e o) (hf : 2 < Module.finrank ℚ D.host.E / 2) (Z : Comp Y.d.Xo₂ Y.d.c₂)
    (la : GlobalTheory.AllWt.Weight (T.Q.Dw j)) {w : Rul Y.d.Xo₂ Y.d.c₂} (hw : w ∈ cuspOn Y.U Z (wtOf (T.Q.Dw j) la 0))
    (hw0 : w ≠ 0) {σ : Y.d.c₂.F →+* ℂ} (hσ : GoodEmb Y.d.c₂ σ) :
    ∀ P ∈ holSub (Y.U σ).X (modelWt (Y.U σ) (wtOf (T.Q.Dw j) la 0)),
      ∃ Q ∈ Submodule.span ℂ (rdU (Y.U σ) '' (cuspOn Y.U Z (wtOf (T.Q.Dw j) la 0) : Set (Rul Y.d.Xo₂ Y.d.c₂))),
        ∀ z ∈ framesOn (Y.U σ) Z, P z.1 z.2 = Q z.1 z.2 := by sorry
