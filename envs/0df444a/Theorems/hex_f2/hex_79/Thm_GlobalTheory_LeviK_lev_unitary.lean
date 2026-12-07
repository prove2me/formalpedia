-- Prove2me | Theorems.hex_f2.hex_79.Thm_GlobalTheory_LeviK_lev_unitary
-- name    : GlobalTheory.LeviK.lev_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:03.067541+00:00
-- url     : https://prove2.me/theorems/f279e6f9-515a-5e47-a98d-3e88910b648f
-- title:
--   Levi K: lev unitary
-- statement:
--   The Levi K construction uses the lev unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L111-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L111-L137

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {R : Type} [CommRing R] (c : R →+* R) {d d₁ : ℕ}

theorem GlobalTheory.LeviK.lev_unitary (J : Matrix (Fin d) (Fin d) R) (J₁ : Matrix (Fin d₁) (Fin d₁) R) (I : Matrix (Fin d) (Fin d₁) R)
    (Q : Matrix (Fin d₁) (Fin d) R) (h3 : J * I.map c = Qᵀ * J₁) (h4 : Iᵀ * J = J₁ * Q.map c) (hg : Iᵀ * J * I.map c = J₁)
    (D : Matrix (Fin d₁) (Fin d₁) R) (hD : (1 + D)ᵀ * J₁ * (1 + D).map c = J₁) :
    (lev I Q D)ᵀ * J * (lev I Q D).map c = J := by sorry
