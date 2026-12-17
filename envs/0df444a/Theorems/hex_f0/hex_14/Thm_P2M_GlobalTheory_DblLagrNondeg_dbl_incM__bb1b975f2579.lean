-- Prove2me | Theorems.hex_f0.hex_14.Thm_P2M_GlobalTheory_DblLagrNondeg_dbl_incM__bb1b975f2579
-- name    : P2M_GlobalTheory_DblLagrNondeg_dbl_incM__bb1b975f2579
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:01:08.671667+00:00
-- url     : https://prove2.me/theorems/f0143733-d02e-53b3-b20b-9d98c104db1a
-- title:
--   P2 M Global Theory Dbl Lagr Nondeg dbl inc M  bb1b975f2579: P2 M Global Theory Dbl Lagr Nondeg dbl inc M  bb1b975f2579
-- statement:
--   The P2 M Global Theory Dbl Lagr Nondeg dbl inc M  bb1b975f2579 construction uses the P2 M Global Theory Dbl Lagr Nondeg dbl inc M  bb1b975f2579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoubledCoordinates.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoubledCoordinates.lean#L64-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_05.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairTransferAlongPlane
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCm
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoubledCoordinates
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblLagrNondeg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_DblLagrNondeg_dbl_incM__bb1b975f2579 {d : ℕ} (J : Matrix (Fin d) (Fin d) E) : dbl (incM F J) = incM F (dbl J) := by sorry

alias «GlobalTheory».«DblLagrNondeg».«dbl_incM'» := P2M_GlobalTheory_DblLagrNondeg_dbl_incM__bb1b975f2579
