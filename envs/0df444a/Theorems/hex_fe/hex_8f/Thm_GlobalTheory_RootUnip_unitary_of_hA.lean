-- Prove2me | Theorems.hex_fe.hex_8f.Thm_GlobalTheory_RootUnip_unitary_of_hA
-- name    : GlobalTheory.RootUnip.unitary_of_hA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:14:46.682701+00:00
-- url     : https://prove2.me/theorems/fe8f4488-e16b-52af-bfc5-11a83a9c89d7
-- title:
--   Root Unip: unitary of h A
-- statement:
--   The Root Unip construction uses the unitary of h A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousUnitaryRootExchangeMap.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousUnitaryRootExchangeMap.lean#L88-L102

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RootUnip
open GlobalTheory.BesselCompare (hA_add hA_smul hA_smul_right)
variable {D : D7} {B : HSp D}

theorem GlobalTheory.RootUnip.unitary_of_hA {M : Matrix (Fin B.rank) (Fin B.rank) (AE D)}
    (h : ∀ x y, hA B (M.mulVec x) (M.mulVec y) = hA B x y) :
    (M.map (cA D))ᵀ * B.gram.map (incA D) * M = B.gram.map (incA D) := by sorry
