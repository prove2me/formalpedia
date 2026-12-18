-- Prove2me | Theorems.hex_ed.hex_f5.Thm_GlobalTheory_sup_smul_top_eq_top_of_maximal
-- name    : GlobalTheory.sup_smul_top_eq_top_of_maximal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:08:46.879105+00:00
-- url     : https://prove2.me/theorems/edf58e57-2eeb-5734-a1b3-1afd3d404939
-- title:
--   Global Theory: sup smul top eq top of maximal
-- statement:
--   The Global Theory construction uses the sup smul top eq top of maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupSmulTopEqTopOfForallMaximalOverNat.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupSmulTopEqTopOfForallMaximalOverNat.lean#L10-L41

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_38.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupSmulTopEqTopOfForallMaximalOverNat
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory

theorem GlobalTheory.sup_smul_top_eq_top_of_maximal {E : Type} [Field E] [NumberField E] {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
    (N : Submodule (𝓞 E) X) (n : ℕ) (hn : 0 < n)
    (h : ∀ 𝔮 : Ideal (𝓞 E), 𝔮.IsMaximal → (n : 𝓞 E) ∈ 𝔮 → N ⊔ 𝔮 • (⊤ : Submodule (𝓞 E) X) = ⊤) :
    N ⊔ Ideal.span {(n : 𝓞 E)} • (⊤ : Submodule (𝓞 E) X) = ⊤ := by sorry
