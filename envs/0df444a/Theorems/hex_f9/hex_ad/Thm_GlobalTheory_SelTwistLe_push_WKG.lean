-- Prove2me | Theorems.hex_f9.hex_ad.Thm_GlobalTheory_SelTwistLe_push_WKG
-- name    : GlobalTheory.SelTwistLe.push_WKG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:52:09.658952+00:00
-- url     : https://prove2.me/theorems/f9ad618f-cf8a-50f6-ab85-db949dc1cd71
-- title:
--   Sel Twist Le: push WKG
-- statement:
--   The Sel Twist Le construction uses the push WKG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NlenLeLenN.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NlenLeLenN.lean#L49-L60

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsUnitReprOne
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions GlobalTheory.SelBaseChange GlobalTheory.BlochKatoBaseChangeLe
open scoped ENNReal
open GlobalTheory GlobalTheory.SelTwistLe
variable (O : Type) [CommRing O] [IsDomain O] (k : ℕ)
variable {O k}

theorem GlobalTheory.SelTwistLe.push_WKG {O' : Type} [CommRing O'] [IsDomain O'] (f : O →+* O') (hf : Function.Injective f)
    {Γ Γ' : Type} [Group Γ] [Group Γ']
    (M : Γ →* Matrix (Fin k) (Fin k) O) (M' : Γ' →* Matrix (Fin k) (Fin k) O') (γ : Γ) (γ' : Γ')
    (h : M' γ' = (M γ).map f) (x : KOG O k) :
    pushKO f hf k (WKG M γ x) = WKG M' γ' (pushKO f hf k x) := by sorry
