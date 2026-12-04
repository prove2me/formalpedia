-- Prove2me | Theorems.hex_e7.hex_7d.Thm_GlobalTheory_HtMinPf_vec_trans
-- name    : GlobalTheory.HtMinPf.vec_trans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:26.512861+00:00
-- url     : https://prove2.me/theorems/e77dd7cf-bb10-55ad-a097-22f64e3c21ed
-- title:
--   Ht Min Pf: vec trans
-- statement:
--   The Ht Min Pf construction uses the vec trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuantitativeMahlerCriterionUnitaryGroup.lean#L49-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuantitativeMahlerCriterionUnitaryGroup.lean#L49-L70

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_07.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspIntegralBasisCovolumeConstantStatement
import Definitions.hex_0e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReducedBasisBoundedTypeOfInstanceStatement
import Definitions.hex_1d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralVectorBasesBoundedFiniteUnitaryClassesStatement
import Definitions.hex_08.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactIntegralUnitaryFinitePartStatement
import Definitions.hex_ea.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuantitativeMahlerCriterionUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.HtMinPf
variable (I : AutInst)

theorem GlobalTheory.HtMinPf.vec_trans (x₁ y : I.Ginf) (γ : GL (Fin I.n) I.E)
    (hx : ∀ v, uMat (x₁ v) = (I.P v)⁻¹ * (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v)
    (u : Fin I.n → I.E) : vec I (x₁ * y) ((γ : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ u) = vec I y u := by sorry
