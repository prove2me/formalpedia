-- Prove2me | Theorems.hex_f4.hex_78.Thm_GlobalTheory_RowLatAdapt_row_lattice_of_local_standard
-- name    : GlobalTheory.RowLatAdapt.row_lattice_of_local_standard
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:20:11.573034+00:00
-- url     : https://prove2.me/theorems/f478a368-c1ab-5d86-98d6-e41b72a38a3f
-- title:
--   Row Lat Adapt: row lattice of local standard
-- statement:
--   The Row Lat Adapt construction uses the row lattice of local standard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeOfLocallyStandardFrame.lean#L88-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeOfLocallyStandardFrame.lean#L88-L129

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_db.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExistsHolds
import Definitions.hex_bd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnimodularOfLocalStandardLatticeTranslatesStatement
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicPartEqSpanScaledFrameUnitriangularStatement
import Definitions.hex_b0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddIsotropicSpanMemLocallyStandardLatticeStatement
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicFrameVectorPrimitiveInInnerLatticeStatement
import Definitions.hex_67.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFlagOfUnitriangularIsotropicShiftStatement
import Definitions.hex_fa.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticePropertiesTransportByIsometryStatement
import Definitions.hex_81.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedConvOfIntegralFlagLatticeStatement
import Definitions.hex_2b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeOfLocallyStandardFrame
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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowLatAdapt

theorem GlobalTheory.RowLatAdapt.row_lattice_of_local_standard : ∀ (D : D7) (Tn : ℕ), Tn ≠ 0 → ∀ (F0 : FlagG (VS D) D.R.rS (Tn : D.host.E)) (G : LFlag (VS D) D.R.rS (Tn : D.host.E)) (Z : LocDat D) (A : ∀ p : PlF D, LocNG.FrameD (locH Z p) D.R.rS), (∀ p, (A p).f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) → ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ n ∈ (A p).N, ∃ L, (A p).IsInner L ∧ lattice₂ D Z.M p Λ = LocNG.img n ((A p).LamStd L)) → ∃ g, Adapt g (lf D F0) G ∧ IsRowLat D F0 (Formalism.HermitianLatticesTheory.gmap g⁻¹ Λ) := by sorry
