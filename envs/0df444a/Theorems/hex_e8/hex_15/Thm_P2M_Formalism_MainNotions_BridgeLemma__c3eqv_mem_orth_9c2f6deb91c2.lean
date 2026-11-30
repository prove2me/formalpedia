-- Prove2me | Theorems.hex_e8.hex_15.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_mem_orth_9c2f6deb91c2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_mem_orth_9c2f6deb91c2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:25:12.603065+00:00
-- url     : https://prove2.me/theorems/e815aadc-ed6e-423c-af21-4b40896024de
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv mem orth 9c2f6deb91c2: P2 M Formalism Main Notions Bridge Lemma  c3eqv mem orth 9c2f6deb91c2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv mem orth 9c2f6deb91c2 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv mem orth 9c2f6deb91c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L17-L18

import Definitions.hex_27.hex_df.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PairsModuloNormFixedQuadruple
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_mem_orth_9c2f6deb91c2 (U : Submodule E S.V) (x : S.V) : x ∈ orth S U ↔ ∀ v ∈ U, S.hT v x = 0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_mem_orth» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_mem_orth_9c2f6deb91c2
