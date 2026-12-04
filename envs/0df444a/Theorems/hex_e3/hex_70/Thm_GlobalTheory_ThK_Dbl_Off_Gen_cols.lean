-- Prove2me | Theorems.hex_e3.hex_70.Thm_GlobalTheory_ThK_Dbl_Off_Gen_cols
-- name    : GlobalTheory.ThK.Dbl.Off.Gen.cols
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:12.292385+00:00
-- url     : https://prove2.me/theorems/e370e607-e799-5323-89f9-01224e72ba09
-- title:
--   Gen: cols
-- statement:
--   The Gen construction uses the cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L82-L90

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}

theorem GlobalTheory.ThK.Dbl.Off.Gen.cols (h : Gen C m) {P : Matrix (Fin n) (Fin n) E} (hP : Pᵀ * Y.J * C.map σ = 0) :
    ∃ X, mat m * incM F P = incM F P + incM F C * X := by sorry
