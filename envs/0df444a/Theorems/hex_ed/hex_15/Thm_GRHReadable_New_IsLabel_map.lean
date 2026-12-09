-- Prove2me | Theorems.hex_ed.hex_15.Thm_GRHReadable_New_IsLabel_map
-- name    : GRHReadable.New.IsLabel.map
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-09T21:28:37.554006+00:00
-- url     : https://prove2.me/theorems/ed1583ed-1c5c-5351-b05b-c31ae826a7f6
-- title:
--   GRHReadable.New.IsLabel.map: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.Hall.GRHReadable.New`, with `open GRHReadable`, `open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Hall _root_.Fintype _root_.ComplexOrder _root_.LinearMap _root_.Matrix.GeneralLinearGroup _root_.LinearMap.GeneralLinearGroup`):
--
--   ```lean
--   lemma IsLabel.map (hc : IsLabel r c) : IsLabel r (c.map (algebraMap k K))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.GaloisRep.Attached.isLabelledAt`, `GRHReadable.New.exists_isChar_descendsTo_labelChar` and `GRHReadable.New.shintani_lift_labelChar` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_60.hex_ea.Def_GRHReadableT016

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New

section LabelDegree

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Hall _root_.Fintype _root_.ComplexOrder _root_.LinearMap _root_.Matrix.GeneralLinearGroup _root_.LinearMap.GeneralLinearGroup

variable {k n : Type*}
  {r : ℕ}
  (K : Type*)
  [Field k]
  [Finite k]
  [Field K]
  [Algebra k K]
  {T : MulChar K ℂ}
  [Fintype n]
  {c : Polynomial k}

lemma IsLabel.map (hc : IsLabel r c) : IsLabel r (c.map (algebraMap k K)) := by
  sorry

end LabelDegree

end New

end
end GRHReadable
end
