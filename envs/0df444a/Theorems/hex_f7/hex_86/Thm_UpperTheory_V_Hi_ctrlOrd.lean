-- Prove2me | Theorems.hex_f7.hex_86.Thm_UpperTheory_V_Hi_ctrlOrd
-- name    : UpperTheory.V.Hi.ctrlOrd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:22.643052+00:00
-- url     : https://prove2.me/theorems/f786c19c-e7bd-5eb4-8cf8-18bb45b1cce4
-- title:
--   Hi: ctrl Ord
-- statement:
--   The Hi construction uses the ctrl Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/CtrlOrd.lean#L220-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/CtrlOrd.lean#L220-L371

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_31.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemLatticeOfValuesAtDoubleCosetReps
import Definitions.hex_80.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntegralFormLiftingControlMap
import Definitions.hex_20.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UpOperatorMapsLatticeOfControlValues
import Definitions.hex_d4.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ClassicalFormsLevelMonotoneAndUpStable
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InjectiveOnSpanOfIntegralFreeSubmodule
import Definitions.hex_f2.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAutomorphicFormWithPrescribedIwahoriValues
import Definitions.hex_15.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFreeLatticeSpanningOrdinaryPart
import Definitions.hex_e2.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi

theorem UpperTheory.V.Hi.ctrlOrd :
    ∀ (Γ Ga Gp : Type) [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) (O Ω : Type) [CommRing O] [IsDomain O] [IsCNL O] [Field Ω] [IsAlgClosed Ω] [Algebra O Ω], Function.Injective (algebraMap O Ω) →
      ∀ (W : WtRep X.I O Ω) (m : ℕ) (τ : X.Ub →* GL (Fin m) O) (θ φ : X.I.T →* Oˣ) (c : ℕ), W.c0 ≤ c →
      (∀ t : X.I.T, (t : Gp) ∈ X.I.Tc c → φ t = 1) →
      (∀ t : X.I.T, algebraMap O Ω (θ t) = algebraMap O Ω (φ t) * W.χ ⟨t, X.I.T_le t.2⟩) →
      ∀ U : Subgroup X.Ub, X.FinLevel U → X.Free τ θ U → (∀ F ∈ X.ClOrd W ((Matrix.GeneralLinearGroup.map (algebraMap O Ω)).comp τ) U c ((Units.map (algebraMap O Ω).toMonoidHom).comp φ), X.ctrl m W F = 0 → F = 0) ∧ (X.ClOrd W ((Matrix.GeneralLinearGroup.map (algebraMap O Ω)).comp τ) U c ((Units.map (algebraMap O Ω).toMonoidHom).comp φ)).map (X.ctrl m W) = Submodule.span Ω (X.mapFn (A := O) (B := Ω) '' (X.Ord τ θ U : Set (X.Fn O m))) := by sorry
