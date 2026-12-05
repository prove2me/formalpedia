-- Prove2me | Theorems.hex_e3.hex_9d.Thm_GlobalTheory_LTExt_exists_lubinTate_char
-- name    : GlobalTheory.LTExt.exists_lubinTate_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:06:59.739681+00:00
-- url     : https://prove2.me/theorems/e39da513-632f-54a0-b3a0-d28afc043f53
-- title:
--   LTExt: exists lubin Tate char
-- statement:
--   The LTExt construction uses the exists lubin Tate char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLubinTateChar.lean#L165-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLubinTateChar.lean#L165-L199

import Mathlib
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_fd.hex_be.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__AlgebraicCharacterWD_071add0eb4a887ba
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootOfUnityFixedDvdWeilGroupDegree
import Definitions.hex_24.hex_48.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_UnitPart
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD
open Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LTExt
variable {E : Type} [Field E] [NumberField E]
variable {Ω : Type} [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {w : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}

theorem GlobalTheory.LTExt.exists_lubinTate_char : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a → ∀ (π : (w.adicCompletion E)ˣ), IsUnifAt w π →
    ∃ c : ↥(Dec (F := E) A) →* (w.adicCompletion E)ˣ,
      Continuous (fun g => ((c g : (w.adicCompletion E)ˣ) : w.adicCompletion E)) ∧
      (∀ σ : Weil h, c ⟨σ, Weil_le_Dec h σ.2⟩ = a σ * π ^ deg σ) ∧ (∀ g, IsUnitAt w (c g)) ∧
      ∀ c' : ↥(Dec (F := E) A) →* (w.adicCompletion E)ˣ,
        Continuous (fun g => ((c' g : (w.adicCompletion E)ˣ) : w.adicCompletion E)) →
        (∀ σ : Weil h, c' ⟨σ, Weil_le_Dec h σ.2⟩ = a σ * π ^ deg σ) → c' = c := by sorry
