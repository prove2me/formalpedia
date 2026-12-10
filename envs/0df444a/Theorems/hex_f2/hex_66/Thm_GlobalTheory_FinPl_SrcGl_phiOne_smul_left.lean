-- Prove2me | Theorems.hex_f2.hex_66.Thm_GlobalTheory_FinPl_SrcGl_phiOne_smul_left
-- name    : GlobalTheory.FinPl.SrcGl.phiOne_smul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:21:35.442964+00:00
-- url     : https://prove2.me/theorems/f26642a5-ba7d-53ac-9e23-6c45caccd053
-- title:
--   Src Gl: phi One smul left
-- statement:
--   The Src Gl construction uses the phi One smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SourceLiftAtGluedPlaceProof.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SourceLiftAtGluedPlaceProof.lean#L34-L48

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_41.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DualLiftInvariance
import Definitions.hex_df.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairOperatorStatement
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactQLat
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeFiniteExpansionsLocalFieldStatement
import Definitions.hex_3d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CaRepApply
import Definitions.hex_fe.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearEquivariantOrthogonalSummandLiftStatement
import Definitions.hex_4a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatTensorIndicatorCharacterFactsStatement
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOneStatement
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SourceLiftAtGluedPlaceProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SrcGl
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem GlobalTheory.FinPl.SrcGl.phiOne_smul_left (g : GL n' k) (P : Pair k n') (Q : Pair k n) (x : Matrix n n' k) :
    phiOne (g • P) Q x = phiOne P Q (x * g.val) := by sorry
