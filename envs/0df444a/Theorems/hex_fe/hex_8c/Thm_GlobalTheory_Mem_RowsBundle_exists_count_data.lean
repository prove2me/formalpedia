-- Prove2me | Theorems.hex_fe.hex_8c.Thm_GlobalTheory_Mem_RowsBundle_exists_count_data
-- name    : GlobalTheory.Mem.RowsBundle.exists_count_data
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:50:39.667525+00:00
-- url     : https://prove2.me/theorems/fe8c8a77-a919-5fd7-9b40-f98544497ae4
-- title:
--   Rows Bundle: exists count data
-- statement:
--   The Rows Bundle construction uses the exists count data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCountData.lean#L203-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCountData.lean#L203-L216

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRightTranslation
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWeakIntegralOfStronglyContinuous
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCompleteDense
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CharFnLocallyConstant
import Definitions.hex_73.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCountData
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField Matrix
open scoped InnerProductSpace ComplexOrder Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsBundle

theorem GlobalTheory.Mem.RowsBundle.exists_count_data (I : AutInst) (H : InfinitePlace I.F → Type) [∀ v, NormedAddCommGroup (H v)]
    [∀ v, InnerProductSpace ℂ (H v)] (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v))
    (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (e : I.Gf → ℂ)
    (hσ : ∀ v (x : Formalism.REAL.UJ (I.ε v)) a b, ⟪σ v (uMat x) a, σ v (uMat x) b⟫_ℂ = ⟪a, b⟫_ℂ)
    (he : Integrable e μf) :
    ∃ (fund : Set I.GA) (Hs : Type) (_ : NormedAddCommGroup Hs) (_ : InnerProductSpace ℂ Hs) (_ : CompleteSpace Hs)
      (σs : I.Ginf → (Hs →L[ℂ] Hs)) (tens : (∀ v, H v) → Hs) (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund))
      (Re : I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsFundDom (I.muA μf) fund ∧ I.IsHilbTensor σ σs tens ∧
      I.IsRightReg μf fund R ∧ I.IsRConvF μf fund R e Re := by sorry
