-- Prove2me | Theorems.hex_f7.hex_5d.Thm_GlobalTheory_WtComb_exists_domWeight_infOf
-- name    : GlobalTheory.WtComb.exists_domWeight_infOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:00:00.032329+00:00
-- url     : https://prove2.me/theorems/f75dd9bc-905e-5090-b155-d75ae93806c3
-- title:
--   Wt Comb: exists dom Weight inf Of
-- statement:
--   The Wt Comb construction uses the exists dom Weight inf Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftWeightParamEqInfinitesimalCharacterOfHalfInt.lean#L23-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftWeightParamEqInfinitesimalCharacterOfHalfInt.lean#L23-L60

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_a2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftWeightParamEqInfinitesimalCharacterOfHalfInt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.WtComb

theorem GlobalTheory.WtComb.exists_domWeight_infOf (n : ℕ) (S : Multiset ℂ) (hc : Multiset.card S = n) (hd : S.Nodup)
    (hm : ∀ x ∈ S, ∃ z : ℤ, x = (z : ℂ) + ((n : ℂ) - 1) / 2) :
    ∃ lam : DomWeight n, NG.infOf lam.w = S := by sorry
