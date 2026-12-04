-- Prove2me | Theorems.hex_f6.hex_f4.Thm_GlobalTheory_FrameProj_localLattice_map
-- name    : GlobalTheory.FrameProj.localLattice_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:54:51.476188+00:00
-- url     : https://prove2.me/theorems/f6f4d5d9-f578-5429-9c8f-5424e6b6a86d
-- title:
--   Frame Proj: local Lattice map
-- statement:
--   The Frame Proj construction uses the local Lattice map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalOrthogonalProjCommComplementUnitary.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalOrthogonalProjCommComplementUnitary.lean#L85-L93

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameProj
variable {D : D7} (Z : LocDat D) (p : PlF D)

theorem GlobalTheory.FrameProj.localLattice_map (f : (VS D).V →ₗ[D.host.E] (VS D).V) (fp : Vp D p →ₗ[(D.s.atP p).Ep] Vp D p)
    (hf : ∀ x, baseChange₂ D p (f x) = fp (baseChange₂ D p x)) (Λ : LV D) :
    lattice₂ D Z.M p (Λ.map (f.restrictScalars (𝓞 D.host.E))) =
      (lattice₂ D Z.M p Λ).map (fp.restrictScalars (Z.M p).L.O) := by sorry
