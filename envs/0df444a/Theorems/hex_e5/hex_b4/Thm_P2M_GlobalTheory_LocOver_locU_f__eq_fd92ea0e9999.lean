-- Prove2me | Theorems.hex_e5.hex_b4.Thm_P2M_GlobalTheory_LocOver_locU_f__eq_fd92ea0e9999
-- name    : P2M_GlobalTheory_LocOver_locU_f__eq_fd92ea0e9999
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:49:04.009671+00:00
-- url     : https://prove2.me/theorems/e5b43875-f150-51e0-8365-b9d582c660ab
-- title:
--   P2 M Global Theory Loc Over loc U f  eq fd92ea0e9999: P2 M Global Theory Loc Over loc U f  eq fd92ea0e9999
-- statement:
--   The P2 M Global Theory Loc Over loc U f  eq fd92ea0e9999 construction uses the P2 M Global Theory Loc Over loc U f  eq fd92ea0e9999 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnsignedLocalTermRowLatticeIsTerm.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnsignedLocalTermRowLatticeIsTerm.lean#L61-L66

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
  Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical
open GlobalTheory GlobalTheory.LocOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_GlobalTheory_LocOver_locU_f__eq_fd92ea0e9999 (Z : LocDat D) (p : PlF D) (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (Tn T'n : ℕ) :
    (locU Z p Λ F F' Tn T'n).f' = fun b => sgnP' D p b • (locTerm Z p Λ F F' Tn T'n).f' b := by sorry

alias «GlobalTheory».«LocOver».«locU_f'_eq» := P2M_GlobalTheory_LocOver_locU_f__eq_fd92ea0e9999
