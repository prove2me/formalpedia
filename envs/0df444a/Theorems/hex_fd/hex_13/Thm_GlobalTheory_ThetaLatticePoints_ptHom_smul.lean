-- Prove2me | Theorems.hex_fd.hex_13.Thm_GlobalTheory_ThetaLatticePoints_ptHom_smul
-- name    : GlobalTheory.ThetaLatticePoints.ptHom_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:32:38.54584+00:00
-- url     : https://prove2.me/theorems/fd13cc80-7e8a-5069-8f71-2565d99bcbc9
-- title:
--   Theta Lattice Points: pt Hom smul
-- statement:
--   The Theta Lattice Points construction uses the pt Hom smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PtHomInjective.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PtHomInjective.lean#L31-L37

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasis
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PtHomInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ThetaLatticePoints

theorem GlobalTheory.ThetaLatticePoints.ptHom_smul (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (a d : ℕ) (c : 𝓞 D.host.K)
    (y : Matrix (Fin d) (Fin a) D.host.E) :
    ptHom D cc δ a d (((c : D.host.K) : D.host.E) • y) =
      (δ * D.host.φ₀ ((c : D.host.K) : D.host.E)) • embV D (tor0 D cc δ) y := by sorry
