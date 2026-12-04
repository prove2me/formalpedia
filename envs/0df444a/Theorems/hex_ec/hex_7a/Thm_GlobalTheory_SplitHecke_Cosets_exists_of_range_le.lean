-- Prove2me | Theorems.hex_ec.hex_7a.Thm_GlobalTheory_SplitHecke_Cosets_exists_of_range_le
-- name    : GlobalTheory.SplitHecke.Cosets.exists_of_range_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:41.912777+00:00
-- url     : https://prove2.me/theorems/ec7aa052-d37b-53c9-a8e0-3bd35b493374
-- title:
--   Cosets: exists of range le
-- statement:
--   The Cosets construction uses the exists of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardCosetsEqSubspacesKernelResidue.lean#L61-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardCosetsEqSubspacesKernelResidue.lean#L61-L80

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorank
import Definitions.hex_66.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLinearEquivMapEqOfFinrankEq
import Definitions.hex_a0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke GlobalTheory.SplitHecke.Cosets
open IsLocalRing
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {p : O}

theorem GlobalTheory.SplitHecke.Cosets.exists_of_range_le (hp : Irreducible p) {n : ℕ} {A A' : Matrix (Fin n) (Fin n) O}
    (h : LinearMap.range (A'.map (residue O)).mulVecLin ≤ LinearMap.range (A.map (residue O)).mulVecLin) :
    ∃ B C : Matrix (Fin n) (Fin n) O, A' = A * B + p • C := by sorry
