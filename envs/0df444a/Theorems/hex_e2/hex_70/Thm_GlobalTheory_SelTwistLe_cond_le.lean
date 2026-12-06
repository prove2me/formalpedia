-- Prove2me | Theorems.hex_e2.hex_70.Thm_GlobalTheory_SelTwistLe_cond_le
-- name    : GlobalTheory.SelTwistLe.cond_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:51:28.55875+00:00
-- url     : https://prove2.me/theorems/e2709b54-faa5-5fa1-8e55-035539852d69
-- title:
--   Sel Twist Le: cond le
-- statement:
--   The Sel Twist Le construction uses the cond le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NlenLeLenN.lean#L191-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NlenLeLenN.lean#L191-L230

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsUnitReprOne
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
import Theorems.hex_41.hex_ff.Thm_GlobalTheory_SelBaseChange_equivariant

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
open Formalism.MainNotions.BlochKatoReduction
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ) (ψ : Formalism.MainNotions.N.GE D.nd →* (D.ntw.Ok i k)ˣ)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.SelTwistLe.cond_le (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i))
    (hψ : ∀ σ ∈ Dec (F := D.host.E) (D.nd.plOm.1 v), ψ σ = 1)
    (x : H1 ((WKG (latTpsi D.ntw i s (toOk D.ntw i k) ψ)).comp (Dec (F := D.host.E) (D.nd.plOm.1 v)).subtype))
    (hx : x ∈ condL D.loc D.ntwbr i s (toOk D.ntw i k) (toOk_inj D.ntw i k) ψ v) :
    cH ((Gen.Trep i s k ψ).comp (Dec (F := D.host.E) (D.nd.plOm.1 v)).subtype)
      ((WKG (latTpsi D.ntw i s (toOk D.ntw i k) ψ)).comp (Dec (F := D.host.E) (D.nd.plOm.1 v)).subtype)
      (toPi _ _) continuous_of_discreteTopology (fun _ _ => equivariant D i s k ψ _ _) x ∈
      Gen.bk (bk0 D) i s k ψ v := by sorry
