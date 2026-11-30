-- Prove2me | Theorems.hex_f2.hex_1c.Thm_P2M_Formalism_MainNotions_BridgeLemma__log_two_factor_nonneg_ab3f39405dbc
-- name    : P2M_Formalism_MainNotions_BridgeLemma__log_two_factor_nonneg_ab3f39405dbc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:03.924232+00:00
-- url     : https://prove2.me/theorems/f21ce08d-0ebd-5abe-a9e8-a717d427bfcc
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  log two factor nonneg ab3f39405dbc: P2 M Formalism Main Notions Bridge Lemma  log two factor nonneg ab3f39405dbc
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  log two factor nonneg ab3f39405dbc construction uses the P2 M Formalism Main Notions Bridge Lemma  log two factor nonneg ab3f39405dbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L226-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L226-L229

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

theorem P2M_Formalism_MainNotions_BridgeLemma__log_two_factor_nonneg_ab3f39405dbc (f : ℕ) (hf : 1 ≤ f) : 0 ≤ lg2f f := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«log_two_factor_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__log_two_factor_nonneg_ab3f39405dbc
