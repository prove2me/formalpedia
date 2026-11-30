-- Prove2me | Theorems.hex_fb.hex_ad.Thm_GlobalTheory_WeilInter_iop_sum
-- name    : GlobalTheory.WeilInter.iop_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:40.42115+00:00
-- url     : https://prove2.me/theorems/fbadf049-0fc1-5b6d-a3b4-3e65c1793288
-- title:
--   Weil Inter: iop sum
-- statement:
--   The Weil Inter construction uses the iop sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeilRepresentationCommHeisenbergIntertwiner.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeilRepresentationCommHeisenbergIntertwiner.lean#L60-L66

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_e9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLatticesFormSelfDualTriples
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsThetaLatticeCorrespondenceWeilOperatorStatement
import Definitions.hex_e4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationThetaMovedLatticeStatement
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosureStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.WeilInter
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.WeilInter.iop_sum {T : Tor D} (A : AddSubgroup (VC D N N')) {B : AddSubgroup (VC D N N')} (hB : Nice D T B)
    [Fintype (B ⧸ A.addSubgroupOf B)] (F : VC D N N' → ℂ) :
    Iop D T A B F = ((Real.sqrt ((A.addSubgroupOf B).index : ℝ))⁻¹ : ℂ) •
      ∑ q : B ⧸ A.addSubgroupOf B, Wd D T ((Quotient.out q : B) : VC D N N') F := by sorry
