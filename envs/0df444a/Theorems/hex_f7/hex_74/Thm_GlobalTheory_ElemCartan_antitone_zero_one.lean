-- Prove2me | Theorems.hex_f7.hex_74.Thm_GlobalTheory_ElemCartan_antitone_zero_one
-- name    : GlobalTheory.ElemCartan.antitone_zero_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:58:24.235409+00:00
-- url     : https://prove2.me/theorems/f7744796-7921-55ca-a127-e8fd29964e53
-- title:
--   Elem Cartan: antitone zero one
-- statement:
--   The Elem Cartan construction uses the antitone zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemCartanDoubleCosetOfLatticeBetweenUniformizer.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemCartanDoubleCosetOfLatticeBetweenUniformizer.lean#L54-L64

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapStandardLatticeEqIffMemGLintAdicStatement
import Definitions.hex_ea.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapDiagUniformizerElementarySublatticeStatement
import Definitions.hex_2f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsMore
import Definitions.hex_2b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCartanDoubleCosetOfLatticeBetweenUniformizer
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LatHecke Formalism.UG
open GlobalTheory GlobalTheory.ElemCartan
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.ElemCartan.antitone_zero_one {n j : ℕ} (a : Fin n → ℤ) (ha : Antitone a)
    (h01 : ∀ i, a i = 0 ∨ a i = 1)
    (hS : (Finset.univ.filter fun i => a i = 1).card = j) (i : Fin n) :
    a i = 1 ↔ (i : ℕ) < j := by sorry
