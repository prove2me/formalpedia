-- Prove2me | Theorems.hex_ed.hex_c8.Thm_GlobalTheory_SplitLift_matrix_prod_ext
-- name    : GlobalTheory.SplitLift.matrix_prod_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:28:03.018882+00:00
-- url     : https://prove2.me/theorems/edc8012f-93c8-5f64-bc76-2d9b5d2cbc3d
-- title:
--   Split Lift: matrix prod ext
-- statement:
--   The Split Lift construction uses the matrix prod ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L242-L247

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.SplitLift.matrix_prod_ext {n : ℕ} {R₁ R₂ R₃ : Type*} (A B : Matrix (Fin n) (Fin n) (R₁ × R₂ × R₃))
    (h₁ : A.map Prod.fst = B.map Prod.fst) (h₂ : A.map (fun q => q.2.1) = B.map (fun q => q.2.1))
    (h₃ : A.map (fun q => q.2.2) = B.map (fun q => q.2.2)) : A = B := by sorry
