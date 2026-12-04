-- Prove2me | Theorems.hex_f7.hex_04.Thm_GlobalTheory_PendOf_Model_IsTm_eq_one
-- name    : GlobalTheory.PendOf.Model.IsTm.eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:07:06.71832+00:00
-- url     : https://prove2.me/theorems/f704e544-559b-5a6c-bba9-61f65e711f85
-- title:
--   Is Tm: eq one
-- statement:
--   The Is Tm construction uses the eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOpenSubgroup.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOpenSubgroup.lean#L30-L42

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
import Theorems.hex_fb.hex_30.Thm_Formalism_L2_Col_Occurs_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.PendOf.Model.IsTm.eq_one {χ : Ine (F := E) A →* ℂˣ} (hχ : IsTm χ) {γ : G E Ω} (hγ : TameGenAt A γ)
    (h1 : χ ⟨γ, hγ.1⟩ = 1) (σ : Ine (F := E) A) : χ σ = 1 := by sorry
