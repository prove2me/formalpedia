-- Prove2me | Theorems.hex_e9.hex_4a.Thm_P2M_GlobalTheory_CentralOps_Rg_envRepAll___of_f6db82b823bd
-- name    : P2M_GlobalTheory_CentralOps_Rg_envRepAll___of_f6db82b823bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:45.623709+00:00
-- url     : https://prove2.me/theorems/e94ae9ea-ea67-5b61-aabb-af19d3b1618a
-- title:
--   P2 M Global Theory Central Ops Rg env Rep All   of f6db82b823bd: P2 M Global Theory Central Ops Rg env Rep All   of f6db82b823bd
-- statement:
--   The P2 M Global Theory Central Ops Rg env Rep All   of f6db82b823bd construction uses the P2 M Global Theory Central Ops Rg env Rep All   of f6db82b823bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/EnvRepAllInjective.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/EnvRepAllInjective.lean#L51-L54

import Mathlib
import Definitions.hex_cb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAutOfMemAutForms
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamilyStatement
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyFunMemSmoothVectors
import Definitions.hex_a7.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightLieDerivativeRealEntryPolynomialFunctionStatement
import Definitions.hex_a7.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_EnvRepAllInjective
import Theorems.hex_c5.hex_58.Thm_P2M_GlobalTheory_CentralOps_envRepAll___of_5d7f467f1a33

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentralOps GlobalTheory.CentralOps.Rg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
open Classical

theorem P2M_GlobalTheory_CentralOps_Rg_envRepAll___of_f6db82b823bd (R : RealPoints θ V) (τ : D.what₂.Tau) (y : ℂ ⊗[ℝ] LieAt V τ) :
    envRepAll R (UniversalEnvelopingAlgebra.ι ℂ (DirectSum.of (fun τ => ℂ ⊗[ℝ] LieAt V τ) τ y)) =
      envRep R τ (UniversalEnvelopingAlgebra.ι ℂ y) := by sorry

alias «GlobalTheory».«CentralOps».«Rg».«envRepAll_ι_of» := P2M_GlobalTheory_CentralOps_Rg_envRepAll___of_f6db82b823bd
