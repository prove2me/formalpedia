-- Prove2me | Theorems.hex_fb.hex_25.Thm_GlobalTheory_PlaneNorm_exists_local_unitNorm_vector
-- name    : GlobalTheory.PlaneNorm.exists_local_unitNorm_vector
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:29:00.14795+00:00
-- url     : https://prove2.me/theorems/fb2543ac-b8ba-47db-a81f-8b375a81dd84
-- title:
--   Plane Norm: exists local unit Norm vector
-- statement:
--   The Plane Norm construction uses the exists local unit Norm vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitNormVectorIsotropicHermitian.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitNormVectorIsotropicHermitian.lean#L13-L62

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_30.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCMIsFieldOrNormSurjectiveStatement
import Definitions.hex_f5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonHermitianGramDetTwoVectorsNeStatement
import Definitions.hex_05.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitNormGramDetPairFieldCaseStatement
import Definitions.hex_85.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitNormVectorIsotropicHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNorm

theorem GlobalTheory.PlaneNorm.exists_local_unitNorm_vector : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [Field K] [Algebra F K] (M : ℕ) (J : Matrix (Fin M) (Fin M) E), 2 ≤ M → IsHermND σ J → (∃ u : Fin M → K ⊗[F] E, u ≠ 0 ∧ hR K σ J u u = 0) → ∀ x y : Fin M → E, hE σ J x x ≠ 0 → hE σ J y y ≠ 0 → ∃ w : Fin M → K ⊗[F] E, IsUnitNorm K σ (-(gram2R K σ J (fun i => inclR K (x i)) w)) ∧ IsUnitNorm K σ (-(gram2R K σ J w (fun i => inclR K (y i)))) := by sorry
