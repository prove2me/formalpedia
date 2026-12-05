-- Prove2me | Theorems.hex_f1.hex_41.Thm_GlobalTheory_Unfold_InnerLoc_sub_sigP_mem
-- name    : GlobalTheory.Unfold.InnerLoc.sub_sigP_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:53:13.762389+00:00
-- url     : https://prove2.me/theorems/f1416c5a-0115-5545-9402-504bc392ebbe
-- title:
--   Inner Loc: sub sig P mem
-- statement:
--   The Inner Loc construction uses the sub sig P mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalInnerLatticeEqOfInnerPreimageEq.lean#L132-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalInnerLatticeEqOfInnerPreimageEq.lean#L132-L152

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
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
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)

theorem GlobalTheory.Unfold.InnerLoc.sub_sigP_mem {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Λ : LV D) {m : ℕ} (l : Fin m → (VS D).V)
    (c : Fin m → Fin D.R.rS → D.host.E) (hl : ∀ i, l i ∈ Λ)
    (hint : ∀ y ∈ Λ, ∀ i, ∃ o : 𝓞 D.host.E, (o : D.host.E) = ∑ k, c i k * phiG G y k)
    (hphi : ∀ y ∈ Λ, phiG G (∑ i, (∑ k, c i k * phiG G y k) • l i) = phiG G y) :
    ∀ z ∈ lattice₂ D Z.M p Λ, z - sigP Z p G l c z ∈ lattice₂ D Z.M p (Lrep Λ G) := by sorry
