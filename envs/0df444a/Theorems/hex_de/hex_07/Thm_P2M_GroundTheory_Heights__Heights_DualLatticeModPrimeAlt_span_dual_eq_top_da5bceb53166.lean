-- Prove2me | Theorems.hex_de.hex_07.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_span_dual_eq_top_da5bceb53166
-- name    : P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_span_dual_eq_top_da5bceb53166
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:53.2848+00:00
-- url     : https://prove2.me/theorems/de072557-c019-5fc5-b2f9-0f5249383f7b
-- title:
--   P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt span dual eq top da5bceb53166: P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt span dual eq top da5bceb53166
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt span dual eq top da5bceb53166 construction uses the P2 M Ground Theory Heights  Heights Dual Lattice Mod Prime Alt span dual eq top da5bceb53166 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeModPrime.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeModPrime.lean#L47-L69

import Mathlib
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_c2.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory.Heights₂.Heights.DualLatticeModPrimeAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_span_dual_eq_top_da5bceb53166 (F : HermLattice K i) :
    Submodule.span K (DualLatticeIndexAlt.dual F.lattice : Set (Fin i → K)) = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualLatticeModPrimeAlt».«span_dual_eq_top» := P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_span_dual_eq_top_da5bceb53166
