-- Prove2me | Theorems.hex_ec.hex_b3.Thm_GlobalTheory_UnipLine_pow_mulVec_shear
-- name    : GlobalTheory.UnipLine.pow_mulVec_shear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:02.321315+00:00
-- url     : https://prove2.me/theorems/ecb3f104-4037-561f-9bb7-9c1bbc191e61
-- title:
--   Unip Line: pow mul Vec shear
-- statement:
--   The Unip Line construction uses the pow mul Vec shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingVectorPreserves.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingVectorPreserves.lean#L39-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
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
open GlobalTheory GlobalTheory.UnipLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UnipLine.pow_mulVec_shear {g : UA σ J} {x y : Fin n → AE F E} {d : AE F E} (hx : mat g *ᵥ x = x)
    (hy : mat g *ᵥ y = y + d • x) (k : ℕ) : mat (g ^ k) *ᵥ y = y + ((k : AE F E) * d) • x := by sorry
