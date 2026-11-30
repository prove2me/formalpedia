-- Prove2me | Theorems.hex_e6.hex_e9.Thm_UpperTheory_V_AlgebraTools_UProd_mk_eq_zero
-- name    : UpperTheory.V.AlgebraTools.UProd.mk_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:09.608739+00:00
-- url     : https://prove2.me/theorems/e6e9eea6-b6a1-485d-a2b2-d85f098540de
-- title:
--   UProd: mk eq zero
-- statement:
--   The UProd construction uses the mk eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L65-L68

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {ι R : Type} [CommRing R] (F : Filter ι) (I : ℕ → Ideal R)
  (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable {F M}

theorem UpperTheory.V.AlgebraTools.UProd.mk_eq_zero {p : ∀ i, M i} :
    ULim.mk F (fun _ => (⊥ : Ideal R)) M p = 0 ↔ ∀ᶠ i in F, p i = 0 := by sorry
