-- Prove2me | Theorems.hex_e9.hex_a3.Thm_GlobalTheory_CongLevel_mem_flagU
-- name    : GlobalTheory.CongLevel.mem_flagU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:55.709457+00:00
-- url     : https://prove2.me/theorems/e9a3e461-2942-55dc-a7c7-b1514cb0da85
-- title:
--   Cong Level: mem flag U
-- statement:
--   The Cong Level construction uses the mem flag U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L146-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L146-L161

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)

theorem GlobalTheory.CongLevel.mem_flagU {N : ℕ} (L : Submodule (𝓞 E) (Sp E N)) (M : ℕ → Submodule (𝓞 E) (Sp E N)) (e : ℕ → Sp E N)
    (r : ℕ) (st : Set ℕ) (hM : ∀ s, M s ≤ L) (hM' : ∀ s x, (q : E)⁻¹ • x ∈ L → x ∈ M s) (he : ∀ s, e s ∈ L)
    (g : Sp E N ≃ₗ[E] Sp E N) (hg : g ∈ stabL E N L) (hc : ∀ x ∈ L, (q : E)⁻¹ • (g x - x) ∈ L) :
    g ∈ LocE.flagU M e r st := by sorry
