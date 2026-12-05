-- Prove2me | Theorems.hex_e7.hex_aa.Thm_P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f
-- name    : P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:34:23.242413+00:00
-- url     : https://prove2.me/theorems/e7aac8e8-03ce-5f91-a0e4-c97c7c480659
-- title:
--   P2 M Global Theory Dual Swap tr F heis  e541a9313c3f: P2 M Global Theory Dual Swap tr F heis  e541a9313c3f
-- statement:
--   The P2 M Global Theory Dual Swap tr F heis  e541a9313c3f construction uses the P2 M Global Theory Dual Swap tr F heis  e541a9313c3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDistributionAutomorphySourceGroup.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDistributionAutomorphySourceGroup.lean#L61-L65

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)

theorem P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f (w : WO S T) (f : WO S T → ℂ) :
    trF (heisO ψ S T w f) = heisO ψ (dualSp T ΛT hT) (dualSp S ΛS hS) wᵀ (trF f) := by sorry

alias «GlobalTheory».«DualSwap».«trF_heis'» := P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f
