-- Prove2me | Theorems.hex_f2.hex_2c.Thm_GlobalTheory_QNormal_unfoldingAffinePointMap_apply_inclusion
-- name    : GlobalTheory.QNormal.unfoldingAffinePointMap_apply_inclusion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:42.486157+00:00
-- url     : https://prove2.me/theorems/f22c3fe2-98fa-5135-be27-4286450ab952
-- title:
--   QNormal: unfolding Affine Point Map apply inclusion
-- statement:
--   The QNormal construction uses the unfolding Affine Point Map apply inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnipotentCharacterArgumentMulStabilizer.lean#L212-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnipotentCharacterArgumentMulStabilizer.lean#L212-L232

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.QNormal
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K]
variable {F : Type} [Field F] {n c : ℕ}

theorem GlobalTheory.QNormal.unfoldingAffinePointMap_apply_inclusion {n' c' : ℕ} (xj : (Fin n' → F) →ₗ[F] (Fin n → F)) (t : Loc.FC n' c' n c → F) (v : Fin n' → F) :
    Loc.xx1 xj t (Loc.inX F n' c' v) = Loc.inX F n c (xj v) := by sorry
