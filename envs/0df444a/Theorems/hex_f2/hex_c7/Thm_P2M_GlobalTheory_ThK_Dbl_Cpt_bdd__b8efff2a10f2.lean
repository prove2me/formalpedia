-- Prove2me | Theorems.hex_f2.hex_c7.Thm_P2M_GlobalTheory_ThK_Dbl_Cpt_bdd__b8efff2a10f2
-- name    : P2M_GlobalTheory_ThK_Dbl_Cpt_bdd__b8efff2a10f2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:42:30.819395+00:00
-- url     : https://prove2.me/theorems/f2c75f6e-9f2f-5802-93fc-f4a14b9e2653
-- title:
--   P2 M Global Theory Th K Dbl Cpt bdd  b8efff2a10f2: P2 M Global Theory Th K Dbl Cpt bdd  b8efff2a10f2
-- statement:
--   The P2 M Global Theory Th K Dbl Cpt bdd  b8efff2a10f2 construction uses the P2 M Global Theory Th K Dbl Cpt bdd  b8efff2a10f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FdEqZero.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FdEqZero.lean#L88-L96

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E}

theorem P2M_GlobalTheory_ThK_Dbl_Cpt_bdd__b8efff2a10f2 {m : ℕ} {J' : Matrix (Fin m) (Fin m) E} (h : Cpt σ J) (h' : Cpt σ J') {f : UA σ J × UA σ J' → ℂ}
    (hc : Continuous f) (hi : ∀ γ ∈ ratU σ J, ∀ δ ∈ ratU σ J', ∀ g g', f (γ * g, δ * g') = f (g, g')) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by sorry

alias «GlobalTheory».«ThK».«Dbl».«Cpt».«bdd₂» := P2M_GlobalTheory_ThK_Dbl_Cpt_bdd__b8efff2a10f2
