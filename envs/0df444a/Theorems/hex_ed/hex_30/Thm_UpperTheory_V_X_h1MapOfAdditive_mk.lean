-- Prove2me | Theorems.hex_ed.hex_30.Thm_UpperTheory_V_X_h1MapOfAdditive_mk
-- name    : UpperTheory.V.X.h1MapOfAdditive_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:47:29.535738+00:00
-- url     : https://prove2.me/theorems/ed3023e4-b049-5ef9-8b78-35e1d79bed7f
-- title:
--   X: h1 Map Of Additive mk
-- statement:
--   The X construction uses the h1 Map Of Additive mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoDefs.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoDefs.lean#L92-L93

import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.X
variable {R R' Γ N W : Type} [CommRing R] [CommRing R'] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [AddCommGroup W] [Module R' W] [TopologicalSpace W] [DiscreteTopology W]
  (τ : Representation R Γ N) (σ : Representation R' Γ W) (ι : N →+ W) (h : ∀ g n, ι (τ g n) = σ g (ι n))

theorem UpperTheory.V.X.h1MapOfAdditive_mk (z : Z1 τ) :
    h1MapOfAdditive τ σ ι h (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cocycleMapOfEquivariant τ σ ι h z) := by sorry
