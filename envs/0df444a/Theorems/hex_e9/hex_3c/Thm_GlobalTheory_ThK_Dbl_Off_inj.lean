-- Prove2me | Theorems.hex_e9.hex_3c.Thm_GlobalTheory_ThK_Dbl_Off_inj
-- name    : GlobalTheory.ThK.Dbl.Off.inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:32.450131+00:00
-- url     : https://prove2.me/theorems/e93c7a8f-af70-5735-8620-a5b0d513cedf
-- title:
--   Off: inj
-- statement:
--   The Off construction uses the inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L152-L157

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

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
variable {γ x : G2 σ Y} {A B : Matrix (Fin n) (Fin n) (AE F E)}

theorem GlobalTheory.ThK.Dbl.Off.inj (h : mat2 γ⁻¹ * dC n (AE F E) = fromRows A B) {Z : Matrix (Fin n) (Fin n) (AE F E)} (a : A * Z = 0) (b : B * Z = 0) :
    Z = 0 := by sorry
