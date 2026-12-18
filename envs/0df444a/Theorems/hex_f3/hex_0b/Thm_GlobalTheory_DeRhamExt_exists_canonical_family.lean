-- Prove2me | Theorems.hex_f3.hex_0b.Thm_GlobalTheory_DeRhamExt_exists_canonical_family
-- name    : GlobalTheory.DeRhamExt.exists_canonical_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:14:22.047644+00:00
-- url     : https://prove2.me/theorems/f30babfd-b129-50df-a7cb-caa3261512d2
-- title:
--   De Rham Ext: exists canonical family
-- statement:
--   The De Rham Ext construction uses the exists canonical family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCanonicalDeRhamRigidExtensionFamily.lean#L48-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCanonicalDeRhamRigidExtensionFamily.lean#L48-L67

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_16.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearCanonicalMapPrimitiveDeRhamRigExtStatement
import Definitions.hex_b7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionPullbackNaturalityStatement
import Definitions.hex_ca.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToRigidifiedExtensionBijectivePNilpotentStatement
import Definitions.hex_54.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianTorsionTowerStatement
import Definitions.hex_a1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalIsoHodgeFiltrationEqRangeInvariantFormsStatement
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageIffLieCorrespondenceDeRhamExtensionStatement
import Definitions.hex_0d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalDeRhamRigidExtensionFamily
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.DeRhamExt

theorem GlobalTheory.DeRhamExt.exists_canonical_family : GlobalTheory.Published.AbelianHodgeDeRham → ∀ (p : ℕ) [Fact p.Prime],
    ∃ e : GlobalTheory.Published.DeRhamVectorExtension.Family p, e.Natural ∧ e.Filtered ∧ e.Tangent ∧
      ∀ ⦃R : Type⦄ [CommRing R] (hR : IsNilpotent (p : R)) ⦃A : Over (Sp R)⦄ [GrpObj A]
        (hA : IsAbelianScheme A) ⦃G : PDivGroup p R⦄ (t : G.TorsionTower A) (c : primDR A),
        IsCan t c (e hR hA t c) := by sorry
