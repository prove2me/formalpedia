-- Prove2me | Theorems.hex_f1.hex_73.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_isGLW_one__d4eeafc193fa
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_isGLW_one__d4eeafc193fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:28:33.984082+00:00
-- url     : https://prove2.me/theorems/f173cf15-8335-5584-a15d-afbb3324988b
-- title:
--   P2 M Formalism Main Notions Column Systems Pf is GLW one  d4eeafc193fa: P2 M Formalism Main Notions Column Systems Pf is GLW one  d4eeafc193fa
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf is GLW one  d4eeafc193fa construction uses the P2 M Formalism Main Notions Column Systems Pf is GLW one  d4eeafc193fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/RestRawTail1Of.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/RestRawTail1Of.lean#L78-L81

import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Definitions.hex_d7.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_HookKeyOrderGeOne
import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_isGLW_one__d4eeafc193fa (k : ℕ) : IsGLW (1 : Matrix (Fin k) (Fin k) (WF X.p X.n')) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«isGLW_one'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_isGLW_one__d4eeafc193fa
