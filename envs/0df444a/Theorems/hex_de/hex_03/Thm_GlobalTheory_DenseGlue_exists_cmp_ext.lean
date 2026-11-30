-- Prove2me | Theorems.hex_de.hex_03.Thm_GlobalTheory_DenseGlue_exists_cmp_ext
-- name    : GlobalTheory.DenseGlue.exists_cmp_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:09:50.887989+00:00
-- url     : https://prove2.me/theorems/de0372af-05d4-509d-94b8-a22e07034e1e
-- title:
--   Dense Glue: exists cmp ext
-- statement:
--   The Dense Glue construction uses the exists cmp ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L214-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L214-L271

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue

theorem GlobalTheory.DenseGlue.exists_cmp_ext {X P : Scheme.{0}} [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Smooth p] [GeometricallyIntegral p] {e : X ⟶ P} (he : e ≫ p = 𝟙 X)
    {V₁ V₂ : X.Opens} {L M : LB P} (hL : IsOn (p ⁻¹ᵁ V₁) L) (hM : IsOn (p ⁻¹ᵁ V₂) M)
    (u : Cmp (p ⁻¹ᵁ U) L M) (hu : IsoOn (p ⁻¹ᵁ U) L M u) (r : RigD e L) (r' : RigD e M)
    (hn : PicGlue.Norm e (p ⁻¹ᵁ U) L M u r r') (W : P.Opens) :
    ∃ w : Cmp W L M, ∀ x ∈ p ⁻¹ᵁ U, ∀ a b, x ∈ W → x ∈ L.U a → x ∈ M.U b →
      gm (𝟙 P) x _ (w a b) = gm (𝟙 P) x _ (u a b) := by sorry
