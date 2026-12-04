-- Prove2me | Theorems.hex_fb.hex_8a.Thm_GlobalTheory_GoodFiniteDim_goodFinite_of_hcFinite
-- name    : GlobalTheory.GoodFiniteDim.goodFinite_of_hcFinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:58.926592+00:00
-- url     : https://prove2.me/theorems/fb8ae8de-cbfc-5afe-9e09-c6959ec01fbb
-- title:
--   Good Finite Dim: good Finite of hc Finite
-- statement:
--   The Good Finite Dim construction uses the good Finite of hc Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFiniteOfHcFinite.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFiniteOfHcFinite.lean#L56-L61

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFiniteOfHcFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev
  Formalism.IndefR
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GoodFiniteDim
variable {D : D7}

theorem GlobalTheory.GoodFiniteDim.goodFinite_of_hcFinite : ∀ D : Formalism.BasicNotions.D7,
    (∀ θ (V : Formalism.BasicNotions.TH.HSp D) S (M : Formalism.IndefR.Mult.DSModel V S) J χ, Formalism.IndefR.Mult.HCFinite θ M J χ) →
      GlobalTheory.HeckeOrthSum.GoodFinite D := by sorry
