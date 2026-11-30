-- Prove2me | Theorems.hex_fb.hex_24.Thm_GlobalTheory_TSetFinCong_local_cong
-- name    : GlobalTheory.TSetFinCong.local_cong
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:03:13.978472+00:00
-- url     : https://prove2.me/theorems/fb24884d-1743-495d-977c-e8de1b817c42
-- title:
--   TSet Fin Cong: local cong
-- statement:
--   The TSet Fin Cong construction uses the local cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteImageHeckeSetSplitPlaceCosets.lean#L36-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteImageHeckeSetSplitPlaceCosets.lean#L36-L97

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteImageHeckeSetSplitPlaceCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
noncomputable section
open GlobalTheory GlobalTheory.TSetFinCong
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem GlobalTheory.TSetFinCong.local_cong (ϖ : v.adicCompletion F) (k N : ℕ) (hϖ : Valued.v ϖ ≤ 1) (hϖ0 : ϖ ≠ 0)
    (a a' b b' g g' : GL (Fin n) (v.adicCompletion F))
    (hai : IntM ((a⁻¹ : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)))
    (hbi : IntM ((b⁻¹ : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)))
    (hb' : IntM (b' : Matrix (Fin n) (Fin n) (v.adicCompletion F)))
    (E F' : Matrix (Fin n) (Fin n) (v.adicCompletion F)) (hE : IntM E) (hF : IntM F')
    (ha : (a' : Matrix (Fin n) (Fin n) (v.adicCompletion F)) = a + ((N : v.adicCompletion F) * ϖ) • E)
    (hb : (b' : Matrix (Fin n) (Fin n) (v.adicCompletion F)) = b + ((N : v.adicCompletion F) * ϖ) • F')
    (hg : (g : Matrix (Fin n) (Fin n) (v.adicCompletion F)) =
      (a : Matrix (Fin n) (Fin n) (v.adicCompletion F)) * Formalism.UG.diagJ n ϖ k * (b : Matrix (Fin n) (Fin n) (v.adicCompletion F)))
    (hg' : (g' : Matrix (Fin n) (Fin n) (v.adicCompletion F)) =
      (a' : Matrix (Fin n) (Fin n) (v.adicCompletion F)) * Formalism.UG.diagJ n ϖ k * (b' : Matrix (Fin n) (Fin n) (v.adicCompletion F))) :
    ∃ X : Matrix (Fin n) (Fin n) (v.adicCompletion F), IntM X ∧
      ((g⁻¹ * g' : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)) = 1 + (N : v.adicCompletion F) • X := by sorry
