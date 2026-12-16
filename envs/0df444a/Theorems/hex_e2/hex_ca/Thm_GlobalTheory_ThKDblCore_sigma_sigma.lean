-- Prove2me | Theorems.hex_e2.hex_ca.Thm_GlobalTheory_ThKDblCore_sigma_sigma
-- name    : GlobalTheory.ThKDblCore.sigma_sigma
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:54:57.520534+00:00
-- url     : https://prove2.me/theorems/e2ca27b6-b8fa-50c3-a2df-13685e7f465f
-- title:
--   Th KDbl Core: sigma sigma
-- statement:
--   The Th KDbl Core construction uses the sigma sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaPairingConstantTerm.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaPairingConstantTerm.lean#L43-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicPairEisensteinExistsStatement
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormYXNeZero
import Definitions.hex_8a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtConvZero
import Definitions.hex_e4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnNormMulQhtPow
import Definitions.hex_b5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHeightBoundedStatement
import Definitions.hex_73.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinUnfoldingRapidDecayStatement
import Definitions.hex_57.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaPairingConstantTerm
import Theorems.hex_18.hex_0b.Thm_GlobalTheory_LeviIdeleHom_sigma_sigma
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKDblCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKDblCore.sigma_sigma (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by sorry
