-- Prove2me | Theorems.hex_ed.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__7cdb36fe0658
-- name    : P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__7cdb36fe0658
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:33.353626+00:00
-- url     : https://prove2.me/theorems/edf54464-7123-55f0-b924-aedf91b02b81
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  7cdb36fe0658: P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  7cdb36fe0658
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  7cdb36fe0658 construction uses the P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  7cdb36fe0658 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/Frames.lean#L94-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/Frames.lean#L94-L109

import Definitions.hex_92.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_RelReal
import Definitions.hex_74.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_Frames
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__7cdb36fe0658 {d : SD σ} (R : RD d) :
    (d.A.IsHerm σ d.B d.r d.s → R.ζ = 1) ∧ (d.A.IsSkew σ d.B d.r d.s → R.ζ = Complex.I) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«ThetaDictR».«zeta_of_sign'» := P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__7cdb36fe0658
