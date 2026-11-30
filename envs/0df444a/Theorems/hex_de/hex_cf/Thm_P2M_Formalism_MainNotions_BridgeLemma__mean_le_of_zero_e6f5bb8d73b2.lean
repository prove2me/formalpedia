-- Prove2me | Theorems.hex_de.hex_cf.Thm_P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_zero_e6f5bb8d73b2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_zero_e6f5bb8d73b2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:00.007055+00:00
-- url     : https://prove2.me/theorems/decfb67d-1155-541a-bbc6-69e2a84e1843
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mean le of zero e6f5bb8d73b2: P2 M Formalism Main Notions Bridge Lemma  mean le of zero e6f5bb8d73b2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mean le of zero e6f5bb8d73b2 construction uses the P2 M Formalism Main Notions Bridge Lemma  mean le of zero e6f5bb8d73b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L243-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L243-L248

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_zero_e6f5bb8d73b2 {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (what₂ : Finset (LatV D)) (N : LatV D → ℕ∞)
    (B : ℝ) (hN : ∀ Λ ∈ what₂, N Λ = 0) : MeanLe D F0 what₂ N B := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mean_le_of_zero» := P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_zero_e6f5bb8d73b2
