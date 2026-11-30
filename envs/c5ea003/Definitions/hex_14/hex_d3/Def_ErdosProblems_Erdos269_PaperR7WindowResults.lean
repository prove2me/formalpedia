-- Prove2me | Definitions.hex_14.hex_d3.Def_ErdosProblems_Erdos269_PaperR7WindowResults
-- name    : ErdosProblems_Erdos269_PaperR7WindowResults
-- status  : Definition
-- author  : @willcook
-- created : 2026-09-27T18:17:49.615129+00:00
-- url     : https://prove2.me/theorems/14d382b7-9b89-4335-87d8-4cfbd866f264
-- title:
--   PaperR7WindowResults
-- statement:
--   Defines the actual integer window base and forcing from dyadic block bases and ordered digits, the short-paper escape predicate, their finite radix product, the height jump index, and the distinct long-paper cap.
-- source:
--   Lean source (Apache-2.0): https://github.com/wcook04/plectis-erdos-lean/blob/cc7e541cf2081c6fef5a5e377d52e365e33b01eb/ErdosProblems/Erdos269/PaperR7WindowResults.lean#L1-L278
--   Related paper by Will Cook (CC-BY-4.0): https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/269/erdos-269-three-prime-running-lcm.tex#L1-L260
--   Paper prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/269/erdos-269-three-prime-running-lcm.tex#L681-L689

import Definitions.hex_0f.hex_6b.Def_ErdosProblems_Erdos269_BoundedRadixTailEscape
import Definitions.hex_c6.hex_78.Def_ErdosProblems_Erdos269_ResidueEscape
import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Definitions.hex_d9.hex_16.Def_ErdosProblems_Erdos269_RestrictedFloorSum
import Definitions.hex_df.hex_f9.Def_ErdosProblems_Erdos269_DyadicBlockMassIdentity
import Definitions.hex_9f.hex_10.Def_ErdosProblems_Erdos269_DyadicBlockThresholdPartition
import Definitions.hex_c3.hex_f4.Def_ErdosProblems_Erdos269_DyadicOrderedTailRecurrence
import Definitions.hex_a8.hex_a1.Def_ErdosProblems_Erdos269_DyadicShellSummability
import Definitions.hex_62.hex_7a.Def_ErdosProblems_Erdos269_IntegralBranchExtinction
import Definitions.hex_df.hex_fe.Def_ErdosProblems_Erdos269_JumpConstraintMajorant
import Definitions.hex_b0.hex_ec.Def_ErdosProblems_Shared_IrrationalRotationStaircase
import Definitions.hex_90.hex_61.Def_ErdosProblems_Erdos269_KernelCarryRank
import Definitions.hex_49.hex_7a.Def_ErdosProblems_Erdos269_PaperR7ActualOrbit
import Definitions.hex_3d.hex_2e.Def_ErdosProblems_Erdos269_PaperR7SeriesIdentification
import Definitions.hex_88.hex_ba.Def_ErdosProblems_Erdos269_RationalLatticeReduction
import Definitions.hex_3e.hex_ad.Def_ErdosProblems_Erdos269_RationalityCarryBridge
import Definitions.hex_fd.hex_14.Def_ErdosProblems_Erdos269_PaperR7RationalBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Round 7: exact window statements at the correct bounds

The short cap is `90 B (a+1)^2`. The long cap is `floor(B Q(n_a))`.
They are separately named. No validity claim about the latter is inferred from
the former. The bounded-length obstruction needs only growth of the long cap,
so it can be proved without assuming the unresolved `X_a <= Q(n_a)` bridge.

No admissions.
-/

namespace ErdosProblems.Erdos269.PaperR7

open scoped BigOperators

noncomputable abbrev actualWindowBase (lo len : ℕ) : ℤ :=
  windowBase (fun a => (dyadicBlockBase235 a : ℤ)) lo len

noncomputable abbrev actualWindowForcing (lo len : ℕ) : ℤ :=
  windowForcing (fun a => (dyadicBlockBase235 a : ℤ))
    (fun a => (dyadicOrderedBlockDigit235 a : ℤ)) lo len

/-- The criterion as printed: positive starting thresholds and the literal cap. -/
def ShortPaperEscape : Prop :=
  ∀ B : ℕ, 0 < B → Nat.Coprime B 30 → ∀ a₀ : ℕ, 1 ≤ a₀ →
    ∃ lo len : ℕ, a₀ ≤ lo ∧ 0 < len ∧
      90 * B * (lo + len + 1) ^ 2 <
        leastPositiveResidue (Int.natAbs (actualWindowBase lo len))
          (-((B : ℤ) * actualWindowForcing lo len))







/-- Natural-number product corresponding to the source's integral window base. -/
noncomputable def actualWindowProduct (lo len : ℕ) : ℕ :=
  ∏ j ∈ Finset.range len, dyadicBlockBase235 (lo + j)

















/-- The long record's actual jump index. -/
def paperJumpIndex (a : ℕ) : ℕ := a + Nat.log 3 (2 ^ a) + Nat.log 5 (2 ^ a)

/-- The long record's exact cap. It is NOT the short note's `90` cap. -/
noncomputable def longPaperCap (B a : ℕ) : ℕ :=
  ⌊(B : ℚ) * carryMajorantQ (paperJumpIndex a)⌋₊









end ErdosProblems.Erdos269.PaperR7


