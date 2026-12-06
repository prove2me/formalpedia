-- Prove2me | Theorems.hex_f9.hex_d3.Thm_GlobalTheory_StabCosetDomain_mat_inv_mul
-- name    : GlobalTheory.StabCosetDomain.mat_inv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:54:47.789227+00:00
-- url     : https://prove2.me/theorems/f9d35325-6c96-569a-a23f-4f585d0c0ccd
-- title:
--   Stab Coset Domain: mat inv mul
-- statement:
--   The Stab Coset Domain construction uses the mat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationUnramifiedIdentity.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationUnramifiedIdentity.lean#L30-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentity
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
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.StabCosetDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.StabCosetDomain.mat_inv_mul {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) :
    mat g⁻¹ * mat g = 1 := by sorry
