-- Prove2me | Theorems.hex_f2.hex_7c.Thm_P2M_GroundTheory_Heights__Theta_isLocLattice_std_e0ed9e7e5f60
-- name    : P2M_GroundTheory_Heights__Theta_isLocLattice_std_e0ed9e7e5f60
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:24:20.311172+00:00
-- url     : https://prove2.me/theorems/f27caa78-bef7-57dc-9a77-5b76ed571ae9
-- title:
--   P2 M Ground Theory Heights  Theta is Loc Lattice std e0ed9e7e5f60: P2 M Ground Theory Heights  Theta is Loc Lattice std e0ed9e7e5f60
-- statement:
--   The P2 M Ground Theory Heights  Theta is Loc Lattice std e0ed9e7e5f60 construction uses the P2 M Ground Theory Heights  Theta is Loc Lattice std e0ed9e7e5f60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L185-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L185-L196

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

theorem P2M_GroundTheory_Heights__Theta_isLocLattice_std_e0ed9e7e5f60 (M : ℕ) : IsLocLattice v (stdLatticeAt (E := E) v M) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«isLocLattice_std» := P2M_GroundTheory_Heights__Theta_isLocLattice_std_e0ed9e7e5f60
