-- Prove2me | Theorems.hex_ed.hex_c5.Thm_PositivityTheory_Sph_M2_ZC_mem_conj
-- name    : PositivityTheory.Sph.M2.ZC.mem_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:11:37.379163+00:00
-- url     : https://prove2.me/theorems/edc56b65-18f2-5687-8ac6-b7dc6f67155c
-- title:
--   ZC: mem conj
-- statement:
--   The ZC construction uses the mem conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IntMFromBlocks.lean#L137-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IntMFromBlocks.lean#L137-L169

import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
import Definitions.hex_1c.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IntMFromBlocks
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {ϖ : L} {c : L →+* L} {q : ℕ} {m : ℕ}

theorem PositivityTheory.Sph.M2.ZC.mem_conj (h : IsUnramInv ϖ c q) {x : Lˣ} (hx : (x : L) = ϖ) {g : GL (Fin m ⊕ Fin m) L} :
    g ∈ (KPW L c m).map (MulAut.conj (zW L m x)).toMonoidHom ↔ g ∈ GW L c m ∧ g.val.toBlocks₂₁ = 0 ∧
      IntM g.val.toBlocks₁₁ ∧ IntM g.val.toBlocks₂₂ ∧ g.val.toBlocks₁₂ ∈ MA m (ϖ⁻¹ * ϖ⁻¹) := by sorry
