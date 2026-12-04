-- Prove2me | Theorems.hex_fc.hex_b6.Thm_GlobalTheory_GalOfCusp_IsConjDualBy_isPolarized
-- name    : GlobalTheory.GalOfCusp.IsConjDualBy.isPolarized
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:35:01.883058+00:00
-- url     : https://prove2.me/theorems/fcb652e1-5b6c-5dd2-8de3-c4672ba46221
-- title:
--   Is Conj Dual By: is Polarized
-- statement:
--   The Is Conj Dual By construction uses the is Polarized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L154-L160

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryHeckeBaseChange
open scoped TensorProduct Topology HeckeCharacterZeroLocus.ThmBIn
open GlobalTheory GlobalTheory.GalOfCusp
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable {E} {a : ℕ}

theorem GlobalTheory.GalOfCusp.IsConjDualBy.isPolarized {π : CuspSub E a} {χ : HChar (maximalRealSubfield E)}
    (h : IsConjDualBy π (compNorm E χ)) {m : ℕ} (hχ : ∀ v, χ.locInf v (-1) = (-1) ^ m) :
    IsPolarized π (χ * quadChar E ^ (m + a)) := by sorry
