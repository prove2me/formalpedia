-- Prove2me | Theorems.hex_fb.hex_52.Thm_GlobalTheory_IdeleTate_Count_exists_finite_key
-- name    : GlobalTheory.IdeleTate.Count.exists_finite_key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:57:08.731593+00:00
-- url     : https://prove2.me/theorems/fb521b1f-bedb-5b0c-98c6-9e6fcd83d967
-- title:
--   Count: exists finite key
-- statement:
--   The Count construction uses the exists finite key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummable.lean#L55-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummable.lean#L55-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay

theorem GlobalTheory.IdeleTate.Count.exists_finite_key (E : Type) [Field E] [NumberField E] (c : ℕ) (hc : 0 < c) :
    ∃ (T : Type) (_ : Finite T) (κ : Ideal (𝓞 E) → AddSubgroup (𝓞 E) → T),
      ∀ (J : Ideal (𝓞 E)) (H H' : AddSubgroup (𝓞 E)), J ≠ ⊥ → (∀ x ∈ H, x ∈ J) → (∀ x ∈ J, (c : 𝓞 E) * x ∈ H') →
        κ J H = κ J H' → H ≤ H' := by sorry
