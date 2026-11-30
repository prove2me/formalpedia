-- Prove2me | Theorems.hex_e7.hex_04.Thm_GlobalTheory_FiniteAdm_sameSS_red_ext
-- name    : GlobalTheory.FiniteAdm.sameSS_red_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:43.569033+00:00
-- url     : https://prove2.me/theorems/e704061a-b5a0-5765-9cbb-02b7bfd7c334
-- title:
--   Finite Adm: same SS red ext
-- statement:
--   The Finite Adm construction uses the same SS red ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L21-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L21-L63

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f4.hex_25.Thm_GlobalTheory_AdmLoc_SameSS_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
variable {O G : Type} [CommRing O] [Group G]

theorem GlobalTheory.FiniteAdm.sameSS_red_ext {A M R : Type} [AddCommGroup A] [Module O A] [AddCommGroup M] [Module O M]
    [AddCommGroup R] [Module O R] (α : Representation O G A) (π : Representation O G M) (χ : G →* Oˣ)
    (e : M ≃ₗ[O] A × O) (b : G → A)
    (he : ∀ g x, e (π g x) = (α g (e x).1 + ((χ g : O) * (e x).2) • b g, (χ g : O) * (e x).2))
    (c : O) (β : Representation O G R) (h : SameSS (modRep α c) β)
    (hc : IsFiniteLength O (QuotSMulTop c O)) :
    SameSS (modRep π c) (β.prod (modRep (scalRep O χ) c)) := by sorry
