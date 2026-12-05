-- Prove2me | Theorems.hex_fa.hex_11.Thm_P2M_GlobalTheory_LocalBlockEntries_ptEntryL_eq__be3501649540
-- name    : P2M_GlobalTheory_LocalBlockEntries_ptEntryL_eq__be3501649540
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:42.189977+00:00
-- url     : https://prove2.me/theorems/fa11ff54-c25d-54b9-85ae-4afa250ff11e
-- title:
--   P2 M Global Theory Local Block Entries pt Entry L eq  be3501649540: P2 M Global Theory Local Block Entries pt Entry L eq  be3501649540
-- statement:
--   The P2 M Global Theory Local Block Entries pt Entry L eq  be3501649540 construction uses the P2 M Global Theory Local Block Entries pt Entry L eq  be3501649540 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalisedBaseFramesRationalPointIsPoint.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalisedBaseFramesRationalPointIsPoint.lean#L18-L26

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualVectorsLocalHermitianFrame
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRationalPointIsPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocalBlockEntries
open Formalism.L2.SG.Pf.AtPt

theorem P2M_GlobalTheory_LocalBlockEntries_ptEntryL_eq__be3501649540 {S : Type} [CommRing S] (L : List (Sˣ × ℕ+)) : ∀ i j : ℕ,
    Formalism.MainNotions.S.Loc.ptEntryL L i j = ptEntry (L.map fun b => ((b.1 : S), (b.2 : ℕ))) i j := by sorry

alias «GlobalTheory».«LocalBlockEntries».«ptEntryL_eq'» := P2M_GlobalTheory_LocalBlockEntries_ptEntryL_eq__be3501649540
