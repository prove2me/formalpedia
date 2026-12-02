-- Prove2me | Theorems.hex_f1.hex_75.Thm_P2M_GroundTheory_Heights__Theta_single_mem_stdLattice_dd816e29842b
-- name    : P2M_GroundTheory_Heights__Theta_single_mem_stdLattice_dd816e29842b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:24:18.080736+00:00
-- url     : https://prove2.me/theorems/f17583a0-9091-5bbf-bb18-e8f915ddff4c
-- title:
--   P2 M Ground Theory Heights  Theta single mem std Lattice dd816e29842b: P2 M Ground Theory Heights  Theta single mem std Lattice dd816e29842b
-- statement:
--   The P2 M Ground Theory Heights  Theta single mem std Lattice dd816e29842b construction uses the P2 M Ground Theory Heights  Theta single mem std Lattice dd816e29842b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L216-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L216-L220

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_GroundTheory_Heights__Theta_single_mem_stdLattice_dd816e29842b {M : ℕ} (i : Fin M) : Pi.single i (1 : E) ∈ stdLattice (E := E) M := by sorry

alias «GroundTheory».«Heights₂».«Theta».«single_mem_stdLattice» := P2M_GroundTheory_Heights__Theta_single_mem_stdLattice_dd816e29842b
