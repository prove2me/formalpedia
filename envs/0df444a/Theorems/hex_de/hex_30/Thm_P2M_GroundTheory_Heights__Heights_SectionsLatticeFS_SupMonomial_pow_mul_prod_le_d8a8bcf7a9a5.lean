-- Prove2me | Theorems.hex_de.hex_30.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_pow_mul_prod_le_d8a8bcf7a9a5
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_pow_mul_prod_le_d8a8bcf7a9a5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:33:36.343346+00:00
-- url     : https://prove2.me/theorems/de306264-d34e-5f8d-bfcd-2a23c89ba226
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial pow mul prod le d8a8bcf7a9a5: P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial pow mul prod le d8a8bcf7a9a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial pow mul prod le d8a8bcf7a9a5 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial pow mul prod le d8a8bcf7a9a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L16-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L16-L60

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_7c.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PSupMonomial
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
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_pow_mul_prod_le_d8a8bcf7a9a5 {ι : Type*} [Fintype ι] (a : ι → ℕ) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    ((∑ i, a i : ℕ) : ℝ) ^ (∑ i, a i) * ∏ i, q i ^ a i ≤
      (∑ i, q i) ^ (∑ i, a i) * ∏ i, (a i : ℝ) ^ a i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«SupMonomial».«pow_mul_prod_le» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_pow_mul_prod_le_d8a8bcf7a9a5
