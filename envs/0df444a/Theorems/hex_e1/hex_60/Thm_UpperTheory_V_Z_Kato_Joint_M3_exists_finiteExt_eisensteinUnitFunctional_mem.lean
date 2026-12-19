-- Prove2me | Theorems.hex_e1.hex_60.Thm_UpperTheory_V_Z_Kato_Joint_M3_exists_finiteExt_eisensteinUnitFunctional_mem
-- name    : UpperTheory.V.Z.Kato.Joint.M3.exists_finiteExt_eisensteinUnitFunctional_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:12:00.687496+00:00
-- url     : https://prove2.me/theorems/e160bae2-8d7f-556b-94a8-f40ba7e815a2
-- title:
--   M3: exists finite Ext eisenstein Unit Functional mem
-- statement:
--   The M3 construction uses the exists finite Ext eisenstein Unit Functional mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/ExistsFiniteExtEisensteinUnitFunctionalMem.lean#L157-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/ExistsFiniteExtEisensteinUnitFunctionalMem.lean#L157-L179

import Definitions.hex_ef.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_RhoFrob
import Definitions.hex_f1.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ExistsFiniteExtEisensteinUnitFunctionalMem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.EisM
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint UpperTheory.V.Z.Kato.Joint.M3
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Z.Kato.Joint.M3.exists_finiteExt_eisensteinUnitFunctional_mem {ι : Qbar l ≃+* ℂ} {e : ℕ} {s : ℂ} {u w : ℤ → ℂ} {ψ : DirichletCharacter ℂ l} {α : ℂ} {B : ℕ} {c : ℕ → ℂ} {v : ℂ}
    (H : MeasMu ι e s u w ψ α B c v) (hs : s * s = 1) :
    ∃ E : IntermediateField ℚ_[l] (Qbar l), FiniteDimensional ℚ_[l] E ∧
      ∀ (M : ℕ) (g : ZMod (l ^ M) → Qbar l), (∀ y, g y ∈ E) → nu0 ι e s u w α B c M g ∈ E := by sorry
