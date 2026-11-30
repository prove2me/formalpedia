-- Prove2me | Theorems.hex_ef.hex_21.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_num_0e6da849029f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_num_0e6da849029f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:11.790133+00:00
-- url     : https://prove2.me/theorems/ef219302-c2b0-5526-a799-ebc6fbaa33f8
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub num 0e6da849029f: P2 M Formalism Main Notions Bridge Lemma  c3sub num 0e6da849029f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub num 0e6da849029f construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub num 0e6da849029f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L250-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L250-L316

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

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_num_0e6da849029f (k f s : ℕ) (A1 De NT Xi : ℝ) (n : Fin 4 → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hprod : ((∏ i, n i : ℕ) : ℝ) ≤ De) (hf : 1 ≤ f) (hA : 0 ≤ A1) (hNT : 1 ≤ NT) (hXi : 0 ≤ Xi) :
    ((n 1 : ℝ) ^ ((k : ℝ) + lg2f f) * ((n 2 : ℝ) ^ ((k : ℝ) + lg2f f) * (n 3 : ℝ) ^ ((k : ℝ) + lg2f f))) *
        (((n 0 : ℝ) / NT) ^ k * ((n 0 : ℝ) * NT) ^ (A1 * s + A1 * Real.log f) * Xi) ≤
      (De / NT) ^ k * (De * NT) ^ (A1 * ((s : ℝ) + cF f)) * De ^ (cF f) * Xi := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_num» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_num_0e6da849029f
