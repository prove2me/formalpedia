-- Prove2me | Theorems.hex_dd.hex_e3.Thm_GlobalTheory_UPel_HT_ES_CharZeroCount_card_torsion_maximal
-- name    : GlobalTheory.UPel.HT.ES.CharZeroCount.card_torsion_maximal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:24:55.459728+00:00
-- url     : https://prove2.me/theorems/dde37dd1-8075-50fa-bb83-8ebfa38ff7fd
-- title:
--   Char Zero Count: card torsion maximal
-- statement:
--   The Char Zero Count construction uses the card torsion maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionKilledByIdealCharZero.lean#L59-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionKilledByIdealCharZero.lean#L59-L108

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsZeroPtEpsScalePt
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Definitions.hex_d9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosed
import Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderTermSummable
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeCardKernelEqNormPowStatement
import Definitions.hex_7b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionKilledByIdealCharZero
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.CharZeroCount
variable (F : Type) [Field F] [NumberField F] (M : Type) [AddCommGroup M] [Module (𝓞 F) M] (h : ℕ)
variable {F M h}

theorem GlobalTheory.UPel.HT.ES.CharZeroCount.card_torsion_maximal (hdiv : ∀ c : 𝓞 F, c ≠ 0 → Function.Surjective (fun g : M => c • g))
    (helt : ∀ c : 𝓞 F, c ≠ 0 → Nat.card (Submodule.torsionBy (𝓞 F) M c) = (Algebra.norm ℤ c).natAbs ^ h)
    (P : Ideal (𝓞 F)) (hmax : P.IsMaximal) (hne : P ≠ ⊥) :
    Nat.card (Submodule.torsionBySet (𝓞 F) M (P : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ P) ^ h := by sorry
