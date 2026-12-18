-- Prove2me | Theorems.hex_df.hex_6b.Thm_PositivityTheory_Rg_BcB_F_FBL_NontrivInfPf_surj_of_finrank_one
-- name    : PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf.surj_of_finrank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:57:58.504026+00:00
-- url     : https://prove2.me/theorems/df6bb6ca-f40e-5c36-8a2b-ec054acebe53
-- title:
--   Nontriv Inf Pf: surj of finrank one
-- statement:
--   The Nontriv Inf Pf construction uses the surj of finrank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/NontrivInfPf.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/NontrivInfPf.lean#L21-L35

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_NontrivInfPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
attribute [local instance] FractionRing.liftAlgebra
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FBL PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf

theorem PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf.surj_of_finrank_one (F : Type) [Field F] [NumberField F] (h : Module.finrank ℚ F = 1) :
    Function.Surjective (algebraMap ℤ (𝓞 F)) := by sorry
