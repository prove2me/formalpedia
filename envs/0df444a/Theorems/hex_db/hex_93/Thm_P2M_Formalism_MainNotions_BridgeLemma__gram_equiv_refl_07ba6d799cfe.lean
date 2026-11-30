-- Prove2me | Theorems.hex_db.hex_93.Thm_P2M_Formalism_MainNotions_BridgeLemma__gram_equiv_refl_07ba6d799cfe
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gram_equiv_refl_07ba6d799cfe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:00.237456+00:00
-- url     : https://prove2.me/theorems/db939c3d-eeef-513d-b8cb-bcd70beb6c66
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gram equiv refl 07ba6d799cfe: P2 M Formalism Main Notions Bridge Lemma  gram equiv refl 07ba6d799cfe
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gram equiv refl 07ba6d799cfe construction uses the P2 M Formalism Main Notions Bridge Lemma  gram equiv refl 07ba6d799cfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L79-L83

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)

theorem P2M_Formalism_MainNotions_BridgeLemma__gram_equiv_refl_07ba6d799cfe {n : ℕ} (Z : Matrix (Fin n) (Fin n) D.host.E) : ZEquiv Z Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gram_equiv_refl» := P2M_Formalism_MainNotions_BridgeLemma__gram_equiv_refl_07ba6d799cfe
