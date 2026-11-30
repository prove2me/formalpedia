-- Prove2me | Theorems.hex_ef.hex_3e.Thm_GlobalTheory_T_isInvertibleUnitaryAdelicMatrix_of_rational_unitary
-- name    : GlobalTheory.T.isInvertibleUnitaryAdelicMatrix_of_rational_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:33:18.51826+00:00
-- url     : https://prove2.me/theorems/ef3e1ad4-ac4f-5697-88e7-c5118a4465a0
-- title:
--   T: is Invertible Unitary Adelic Matrix of rational unitary
-- statement:
--   The T construction uses the is Invertible Unitary Adelic Matrix of rational unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInvertibleUnitaryAdelicMatrixOfRationalUnitaryStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInvertibleUnitaryAdelicMatrixOfRationalUnitaryStatement.lean#L8-L9

import Mathlib
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isInvertibleUnitaryAdelicMatrix_of_rational_unitary : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (γ : Matrix (Fin r) (Fin r) E), γ.det ≠ 0 → (∀ x y, herm G (γ *ᵥ x) (γ *ᵥ y) = herm G x y) → IsUA (IsCMField.complexConj E) G (ratM (maximalRealSubfield E) γ) := by sorry
