-- Prove2me | Theorems.hex_e6.hex_38.Thm_PositivityTheory_SiegelWeilFormula_KSplit_fP_unitary
-- name    : PositivityTheory.SiegelWeilFormula.KSplit.fP_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:51:14.808289+00:00
-- url     : https://prove2.me/theorems/e6384c23-67cb-58bc-8e4d-509ee32395c6
-- title:
--   KSplit: f P unitary
-- statement:
--   The KSplit construction uses the f P unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/GIinvCut.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/GIinvCut.lean#L107-L109

import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_84.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_ActUDiagMonomial
import Definitions.hex_51.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_GIinvA
import Definitions.hex_7a.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_GIinvCut
import Theorems.hex_93.hex_bc.Thm_PositivityTheory_SiegelWeilFormula_KSplitA_fP_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KSplit.fP_unitary {m n : ℕ} (u : Matrix (Fin m) (Fin m) ℂ) (hu : u ∈ Matrix.unitaryGroup (Fin m) ℂ) (P : PX m n)
    (v : Matrix (Fin m) (Fin n) ℂ) : fP P (u * v) = fP (actU u P) v := by sorry
