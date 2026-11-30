-- Prove2me | Theorems.hex_f1.hex_14.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_sigma_fin_a8bbff04e8ee
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_sigma_fin_a8bbff04e8ee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:30.956755+00:00
-- url     : https://prove2.me/theorems/f114488b-e3d5-5a85-97f4-897a24370b0c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub encard sigma fin a8bbff04e8ee: P2 M Formalism Main Notions Bridge Lemma  c3sub encard sigma fin a8bbff04e8ee
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub encard sigma fin a8bbff04e8ee construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub encard sigma fin a8bbff04e8ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L56-L70

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_sigma_fin_a8bbff04e8ee {α β : Type*} (B : α → Set β) (b : ℝ≥0∞) (s : Finset α)
    (h : ∀ a ∈ s, (((B a).encard : ℕ∞) : ℝ≥0∞) ≤ b) :
    ((({p : α × β | p.1 ∈ s ∧ p.2 ∈ B p.1}).encard : ℕ∞) : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) * b := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_encard_sigma_fin» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_sigma_fin_a8bbff04e8ee
