-- Prove2me | Theorems.hex_ee.hex_4f.Thm_GlobalTheory_AdelicU_hermitianSpaceBaseLattice_eq_frameLattice
-- name    : GlobalTheory.AdelicU.hermitianSpaceBaseLattice_eq_frameLattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:22:50.465212+00:00
-- url     : https://prove2.me/theorems/ee4fe223-44ee-50c0-ac7f-45d81864b22c
-- title:
--   Adelic U: hermitian Space Base Lattice eq frame Lattice
-- statement:
--   The Adelic U construction uses the hermitian Space Base Lattice eq frame Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L514-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L514-L514

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)

theorem GlobalTheory.AdelicU.hermitianSpaceBaseLattice_eq_frameLattice : Formalism.MainNotions.StandardLattice.L0c D V = (frameLat V : Set _) := by sorry
