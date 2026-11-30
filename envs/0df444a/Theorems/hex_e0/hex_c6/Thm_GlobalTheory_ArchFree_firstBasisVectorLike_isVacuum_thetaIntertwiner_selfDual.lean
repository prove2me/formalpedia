-- Prove2me | Theorems.hex_e0.hex_c6.Thm_GlobalTheory_ArchFree_firstBasisVectorLike_isVacuum_thetaIntertwiner_selfDual
-- name    : GlobalTheory.ArchFree.firstBasisVectorLike.isVacuum_thetaIntertwiner_selfDual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:25:08.575946+00:00
-- url     : https://prove2.me/theorems/e0c6f1fc-0c5f-5f6a-ae2d-02834e7ff9e3
-- title:
--   first Basis Vector Like: is Vacuum theta Intertwiner self Dual
-- statement:
--   The first Basis Vector Like construction uses the is Vacuum theta Intertwiner self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VacuumImageIntertwinerSelfDualPair.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VacuumImageIntertwinerSelfDualPair.lean#L17-L23

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExistStatement
import Definitions.hex_cd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumImageIntertwinerSelfDualPair
import Theorems.hex_fe.hex_ab.Thm_GlobalTheory_VacuumMove_isVacuum_thetaIntertwiner_selfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ArchFree GlobalTheory.ArchFree.firstBasisVectorLike
open GlobalTheory.VacuumMove

theorem GlobalTheory.ArchFree.firstBasisVectorLike.isVacuum_thetaIntertwiner_selfDual : ∀ (D : D7), ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (t0 : ℂ), Crv D cc δ → GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (a d : ℕ) L L' L₁ L₁', SD D L → SD D L' → SD D L₁ → SD D L₁' → ∀ G, ThetaVectorUpToUnits D (tor0 D cc δ) t0 L L' G → ThetaVectorUpToUnits D (tor0 D cc δ) t0 L₁ L₁' (Iop D (tor0 D cc δ) (La D (tor0 D cc δ) L L') (La D (tor0 D cc δ) L₁ L₁') (G : VC D a d → ℂ)) := by sorry
