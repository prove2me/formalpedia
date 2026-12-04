-- Prove2me | Theorems.hex_e7.hex_57.Thm_GlobalTheory_Mem_R3_DefLatBC_exists_dual_family
-- name    : GlobalTheory.Mem.R3.DefLatBC.exists_dual_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:51:04.109249+00:00
-- url     : https://prove2.me/theorems/e757c718-7e5f-5b30-8a06-c3fc69766bca
-- title:
--   Def Lat BC: exists dual family
-- statement:
--   The Def Lat BC construction uses the exists dual family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L17-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L17-L62

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K']

theorem GlobalTheory.Mem.R3.DefLatBC.exists_dual_family [NumberField K] [NumberField K'] (φ : K →+* K') :
    ∃ (m : ℕ) (b : Fin m → 𝓞 K') (F : Fin m → K' →+ K), (∀ i a x, F i (φ a * x) = a * F i x) ∧
      (∀ i (a : 𝓞 K'), ∃ r : 𝓞 K, F i (algebraMap (𝓞 K') K' a) = algebraMap (𝓞 K) K r) ∧
      ∀ x, x = ∑ i, algebraMap (𝓞 K') K' (b i) * φ (F i x) := by sorry
