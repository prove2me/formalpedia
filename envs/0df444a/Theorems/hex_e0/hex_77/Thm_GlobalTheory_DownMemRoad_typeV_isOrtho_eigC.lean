-- Prove2me | Theorems.hex_e0.hex_77.Thm_GlobalTheory_DownMemRoad_typeV_isOrtho_eigC
-- name    : GlobalTheory.DownMemRoad.typeV_isOrtho_eigC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:39:51.836166+00:00
-- url     : https://prove2.me/theorems/e077190c-f2be-424a-ad77-2655f5dcc523
-- title:
--   Down Mem Road: type V is Ortho eig C
-- statement:
--   The Down Mem Road construction uses the type V is Ortho eig C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemBiSupOfOrthogonal.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemBiSupOfOrthogonal.lean#L60-L67

import Mathlib
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaEigenspaceMapping
import Definitions.hex_95.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftOfEachRow
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoLocAppendSingleton
import Definitions.hex_e2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemBiSupOfOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DownMemRoad
open Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceMapping GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftOfEachComponent GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.DownMemRoad.typeV_isOrtho_eigC {i : N.Loc} (hT : TypeOrth N A i) {x : N.X i} {P : A.AV i}
    (hP : A.ptV i P ≠ some x) : A.typeV i P ⟂ eigC N A i x := by sorry
