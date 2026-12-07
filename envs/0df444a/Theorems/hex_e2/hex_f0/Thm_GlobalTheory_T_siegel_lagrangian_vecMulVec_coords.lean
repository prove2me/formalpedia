-- Prove2me | Theorems.hex_e2.hex_f0.Thm_GlobalTheory_T_siegel_lagrangian_vecMulVec_coords
-- name    : GlobalTheory.T.siegel_lagrangian_vecMulVec_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:02:39.9589+00:00
-- url     : https://prove2.me/theorems/e2f0c54d-2e90-5a93-a3db-302c7abc623e
-- title:
--   T: siegel lagrangian vec Mul Vec coords
-- statement:
--   The T construction uses the siegel lagrangian vec Mul Vec coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLagrangianVecMulVecCoordsStatement.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLagrangianVecMulVecCoordsStatement.lean#L13-L19

import Mathlib
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLagrangianVecMulVecCoords
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_fe.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLagrangianVecMulVecCoordsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_lagrangian_vecMulVec_coords : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n d : ℕ) (κ : Type) [Fintype κ]
    (De : Matrix (Fin d) (Fin n ⊕ Fin n) (AE F E) →ₗ[AF F] (κ → AF F) × (κ → AF F))
    (D : Matrix (Fin d) (Fin n ⊕ Fin n) E →ₗ[F] (κ → F) × (κ → F)), (∀ u, De (incM F u) = GlobalTheory.SiegelConv.ratP (D u)) →
    ∀ (w : Fin d → E) (t : Fin n × Fin (Module.finrank F E) → AF F),
      De (Matrix.vecMulVec (incV F w) (Sum.elim (GlobalTheory.SiegelConv.basisMap F E n t) (GlobalTheory.SiegelConv.basisMap F E n t))) =
        GlobalTheory.SiegelConv.extA (D ∘ₗ GlobalTheory.SiegelConv.vvMap F (n := n) w) t := by sorry
