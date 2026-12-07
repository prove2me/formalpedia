-- Prove2me | Theorems.hex_f9.hex_84.Thm_GlobalTheory_EisCT_isotropic_frame_first_column_isotropic
-- name    : GlobalTheory.EisCT.isotropic_frame_first_column_isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:05:37.011479+00:00
-- url     : https://prove2.me/theorems/f9843db9-4e63-5941-bca4-99e21751e565
-- title:
--   Eis CT: isotropic frame first column isotropic
-- statement:
--   The Eis CT construction uses the isotropic frame first column isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesFunctionalBound.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesFunctionalBound.lean#L20-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_cd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesFunctionalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.EisCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem GlobalTheory.EisCT.isotropic_frame_first_column_isotropic {n r : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
    {X : Matrix (Fin n) (Fin (r + 1)) E} (hX : cT (σ : E →+* E) X * J * X = 0) :
    cT (σ : E →+* E) (col0 X) * J * col0 X = 0 := by sorry
