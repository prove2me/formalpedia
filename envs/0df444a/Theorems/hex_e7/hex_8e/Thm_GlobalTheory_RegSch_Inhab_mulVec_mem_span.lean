-- Prove2me | Theorems.hex_e7.hex_8e.Thm_GlobalTheory_RegSch_Inhab_mulVec_mem_span
-- name    : GlobalTheory.RegSch.Inhab.mulVec_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:12:09.560961+00:00
-- url     : https://prove2.me/theorems/e78e1227-4484-5a60-b76f-7747f8230134
-- title:
--   Inhab: mul Vec mem span
-- statement:
--   The Inhab construction uses the mul Vec mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L182-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L182-L188

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}

theorem GlobalTheory.RegSch.Inhab.mulVec_mem_span {k n : ℕ} (A : Matrix (Fin n) (Fin k) D.host.E) {N : Submodule (𝓞 D.host.E) (Fin k → D.host.E)}
    (hN : Submodule.IsLattice D.host.E N) {L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (h : ∀ a ∈ N, A *ᵥ a ∈ L)
    (z : Fin k → D.host.E) : A *ᵥ z ∈ Submodule.span D.host.E (L : Set (Fin n → D.host.E)) := by sorry
