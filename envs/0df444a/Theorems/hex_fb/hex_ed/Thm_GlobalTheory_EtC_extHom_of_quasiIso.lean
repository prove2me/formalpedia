-- Prove2me | Theorems.hex_fb.hex_ed.Thm_GlobalTheory_EtC_extHom_of_quasiIso
-- name    : GlobalTheory.EtC.extHom_of_quasiIso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:37:36.441047+00:00
-- url     : https://prove2.me/theorems/fbedcc5a-71de-5813-a0e2-077ddaa34132
-- title:
--   Et C: ext Hom of quasi Iso
-- statement:
--   The Et C construction uses the ext Hom of quasi Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendChainMapAlongQuasiIsoKInjective.lean#L34-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendChainMapAlongQuasiIsoKInjective.lean#L34-L56

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
import Definitions.hex_18.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory.EtC.ExtHom

theorem GlobalTheory.EtC.extHom_of_quasiIso : ∀ (R : Type) [CommRing R] (F : Shv R) (T I : Cx R) [I.IsKInjective] [I.IsStrictlyGE 0] (ε : sgl F ⟶ T) [QuasiIso ε], (∀ a : sgl F ⟶ I, ∃ m : T ⟶ I, ε ≫ m = a) ∧ ∀ m m' : T ⟶ I, ε ≫ m = ε ≫ m' → Nonempty (Homotopy m m') := by sorry
