-- Prove2me | Theorems.hex_e7.hex_a6.Thm_GlobalTheory_FunObj_HatFrame_smul_mem_frGrp
-- name    : GlobalTheory.FunObj.HatFrame.smul_mem_frGrp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:17:55.986487+00:00
-- url     : https://prove2.me/theorems/e7a689d0-d65b-5fbe-984a-32863d95f36e
-- title:
--   Hat Frame: smul mem fr Grp
-- statement:
--   The Hat Frame construction uses the smul mem fr Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L92-L97

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.DIV GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => Formalism.L2.Herm.intAf F E
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.FunObj.HatFrame.smul_mem_frGrp (β : GL (Fin n) 𝒜) (β' : GL (Fin m) 𝒜) {I : Ideal 𝒮} {s : 𝒮} (hs : s ∈ I)
    {w : Matrix (Fin m) (Fin n) 𝒜} (hw : ∀ i j, HMul.hMul (HMul.hMul (β'⁻¹).val w) β.val i j ∈ 𝒮) :
    (s : 𝒜) • w ∈ frGrp β β' I := by sorry
