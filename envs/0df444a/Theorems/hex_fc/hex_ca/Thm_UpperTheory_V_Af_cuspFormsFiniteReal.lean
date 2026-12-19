-- Prove2me | Theorems.hex_fc.hex_ca.Thm_UpperTheory_V_Af_cuspFormsFiniteReal
-- name    : UpperTheory.V.Af.cuspFormsFiniteReal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:05:52.967477+00:00
-- url     : https://prove2.me/theorems/fcca226f-8f23-551b-9804-fd93aa10ca52
-- title:
--   Af: cusp Forms Finite Real
-- statement:
--   The Af construction uses the cusp Forms Finite Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/PCuspFin.lean#L31-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/PCuspFin.lean#L31-L83

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_d6.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_TypePoly
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
import Definitions.hex_a3.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspFin
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V

theorem UpperTheory.V.Af.cuspFormsFiniteReal :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (L : Subgroup (GL (Fin a) (Af F))), IsOpen (L : Set (GL (Fin a) (Af F))) → ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (TR.Kinf F a) W), GlobalTheory.Published.AutFin.IsContRep ρ → ∀ c : InfinitePlace F → ℂ → ℂ, FiniteDimensional ℂ (Submodule.span ℂ {φ : TR.Sm F a | TR.IsCuspForm φ ∧ (∀ k ∈ L, TR.finRep F a k φ = φ) ∧ (∀ g : GA F a, (fun k : TR.Kinf F a => (TR.cptRep F a k φ).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) ∧ ∀ v u, TR.cap v u φ = c v u • φ}) := by sorry
