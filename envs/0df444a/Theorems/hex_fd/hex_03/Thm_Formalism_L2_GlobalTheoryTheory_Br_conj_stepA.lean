-- Prove2me | Theorems.hex_fd.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_Br_conj_stepA
-- name    : Formalism.L2.GlobalTheoryTheory.Br.conj_stepA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:37:05.496202+00:00
-- url     : https://prove2.me/theorems/fd03f6ed-4725-58a2-b4e1-351a030692c7
-- title:
--   Br: conj step A
-- statement:
--   The Br construction uses the conj step A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClsCrdEqGlob.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClsCrdEqGlob.lean#L91-L95

import Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
import Definitions.hex_a8.hex_34.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapPropertiesOfSymmetricForms
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.conj_stepA (w : HeightOneSpectrum (𝓞 F)) (Y κ : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin n) E)
    (h : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ = Y * κ * Y⁻¹) (x : Fin n → E) :
    ((bc (prV (E := E) w) Y)⁻¹).val *ᵥ (fun a => inclE (F := F) (w.adicCompletion F) ((γ.val *ᵥ x) a)) =
      (bc (prV (E := E) w) κ).val *ᵥ (((bc (prV (E := E) w) Y)⁻¹).val *ᵥ fun a => inclE (F := F) (w.adicCompletion F) (x a)) := by sorry
