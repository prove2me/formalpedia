-- Prove2me | Theorems.hex_db.hex_ad.Thm_GlobalTheory_FinPlaceDense_tendsto_idemS_smul
-- name    : GlobalTheory.FinPlaceDense.tendsto_idemS_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:24:49.452388+00:00
-- url     : https://prove2.me/theorems/dbad3627-8412-5cb5-9d8c-b3a746eb405d
-- title:
--   Fin Place Dense: tendsto idem S smul
-- statement:
--   The Fin Place Dense construction uses the tendsto idem S smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitaryDenseClosureLocal.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitaryDenseClosureLocal.lean#L63-L75

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_43.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximation
import Definitions.hex_39.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Filter Topology GlobalTheory.AdelicLocalPoint
noncomputable section
open GlobalTheory GlobalTheory.FinPlaceDense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.FinPlaceDense.tendsto_idemS_smul (x : AE F E) :
    Tendsto (fun T : Finset (Pl F) => idemS T • x) atTop (𝓝 (idemFin F • x)) := by sorry
