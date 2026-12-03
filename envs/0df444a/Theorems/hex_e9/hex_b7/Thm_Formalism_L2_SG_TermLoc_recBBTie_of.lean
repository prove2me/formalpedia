-- Prove2me | Theorems.hex_e9.hex_b7.Thm_Formalism_L2_SG_TermLoc_recBBTie_of
-- name    : Formalism.L2.SG.TermLoc.recBBTie_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:21:53.306594+00:00
-- url     : https://prove2.me/theorems/e9b721db-45fd-5663-90af-c0ef8c90f720
-- title:
--   Term Loc: rec BBTie of
-- statement:
--   The Term Loc construction uses the rec BBTie of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermLoc.lean#L400-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermLoc.lean#L400-L410

import Mathlib
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem Formalism.L2.SG.TermLoc.recBBTie_of (Z : LocDat D) (hT : BBTie D Z) (Y : TermTie D) (u u' : D.what₂.Word) (hY : RecBBGlob D Y u u')
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (hfl : ∀ γ : D.s.Term u u', Y.fl γ = lf D F0)
    (hrow : ∀ γ : D.s.Term u u', IsRowLat D F0 (Y.abelian₂ γ))
    (hok : ∀ γ : D.s.Term u u', FrameOK D (Y.abelian₂ γ) (Y.fl' γ))
    (hMI : ∀ γ : D.s.Term u u', MplusIndep (Y.abelian₂ γ) (lf D F0) (gS D) (Y.fl' γ)) : RecBBTie D Z Y u u' := by sorry
