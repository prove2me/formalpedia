-- Prove2me | Theorems.hex_e4.hex_ff.Thm_UpperTheory_V_Loc_PosPhi_ctr_mem_Fil
-- name    : UpperTheory.V.Loc.PosPhi.ctr_mem_Fil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:33.71161+00:00
-- url     : https://prove2.me/theorems/e4ff79a3-e07f-564e-8676-8fcf77bc4b3d
-- title:
--   Pos Phi: ctr mem Fil
-- statement:
--   The Pos Phi construction uses the ctr mem Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PosExact.lean#L217-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PosExact.lean#L217-L225

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_5a.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CharFil
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_26.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrField
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_9f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumOfIsCrys
import Definitions.hex_8e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamConcreteRings
import Definitions.hex_d2.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PhiMul
import Definitions.hex_1c.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreExtra
import Definitions.hex_34.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PosExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PosPhi
variable {l : ℕ} [Fact l.Prime]
variable {E V : Type} [Field E] [Algebra ℚ_[l] E] [AddCommGroup V] [Module E V] [Module ℚ_[l] V]
    [IsScalarTower ℚ_[l] E V]

theorem UpperTheory.V.Loc.PosPhi.ctr_mem_Fil (K : FinExt l) (a : ℤ) (μ : V →ₗ[ℚ_[l]] ℚ_[l]) {y : V ⊗[ℚ_[l]] Bdr l}
    (hy : y ∈ FilV ((PP l).PD K) (LL := E) (V := V) a) : ctr (Bdr l) μ y ∈ ((PP l).PD K).Fil a := by sorry
