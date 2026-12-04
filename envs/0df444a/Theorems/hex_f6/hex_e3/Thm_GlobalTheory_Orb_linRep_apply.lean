-- Prove2me | Theorems.hex_f6.hex_e3.Thm_GlobalTheory_Orb_linRep_apply
-- name    : GlobalTheory.Orb.linRep_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:21:47.751227+00:00
-- url     : https://prove2.me/theorems/f6e3de79-4c14-50f1-aa2a-17e7f15b9461
-- title:
--   Orb: lin Rep apply
-- statement:
--   The Orb construction uses the lin Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L323-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L323-L324

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group Q] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
  {F : G → ℂ}
include ho hc
variable {r : K →* Q} (hr : Function.Surjective r) (hk : IsOpen (r.ker : Set K))
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ Q W)
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] ho hc

theorem GlobalTheory.Orb.linRep_apply {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] (π : G →* (H →L[ℂ] H)) (g : G)
    (v : H) : linRep π g v = π g v := by sorry

attribute [defeq] GlobalTheory.Orb.linRep_apply
