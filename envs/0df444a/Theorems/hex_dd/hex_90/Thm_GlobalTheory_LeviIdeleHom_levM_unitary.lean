-- Prove2me | Theorems.hex_dd.hex_90.Thm_GlobalTheory_LeviIdeleHom_levM_unitary
-- name    : GlobalTheory.LeviIdeleHom.levM_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:12:08.590478+00:00
-- url     : https://prove2.me/theorems/dd90cc5a-9b2a-5c13-86ff-13f1727b2af6
-- title:
--   Levi Idele Hom: lev M unitary
-- statement:
--   The Levi Idele Hom construction uses the lev M unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L58-L77

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory GlobalTheory.LeviIdeleHom
open Matrix
variable {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {x y a b : n → R}

theorem GlobalTheory.LeviIdeleHom.levM_unitary (c : R →+* R) (hc : ∀ r, c (c r) = r) {J : Matrix n n R}
    (ha : J *ᵥ (c ∘ y) = a) (hb : J *ᵥ (c ∘ x) = -b) (hxJ : x ᵥ* J = c ∘ b) (hyJ : y ᵥ* J = -(c ∘ a))
    (hax : a ⬝ᵥ x = 1) (hay : a ⬝ᵥ y = 0) (hbx : b ⬝ᵥ x = 0) (hby : b ⬝ᵥ y = 1)
    {t s : R} (h1 : t * c s = 1) (h2 : s * c t = 1) :
    (levM x y a b t s)ᵀ * J * (levM x y a b t s).map c = J := by sorry
