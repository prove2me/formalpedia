-- Prove2me | Theorems.hex_f8.hex_6e.Thm_GlobalTheory_Mem_LevFin_conj_extE_cong
-- name    : GlobalTheory.Mem.LevFin.conj_extE_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:52:17.809023+00:00
-- url     : https://prove2.me/theorems/f86e62b9-b762-5664-a023-9e052d3db64e
-- title:
--   Lev Fin: conj ext E cong
-- statement:
--   The Lev Fin construction uses the conj ext E cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L115-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L115-L130

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]

theorem GlobalTheory.Mem.LevFin.conj_extE_cong {n c q j : ℕ} (hq : (q : E) ≠ 0) (ex : ℕ → ℕ) (h : Sp E (n + c) ≃ₗ[E] Sp E (n + c))
    (hb : ∀ x ∈ LocE.lamY P q n c ex, h⁻¹ x ∈ LocE.lamY P q n c ex ∧ ((q : E) ^ j) • h x ∈ LocE.lamY P q n c ex)
    (κ : Sp E n ≃ₗ[E] Sp E n) (hκ : ∀ x ∈ stdAt E n P, ((q ^ (j + 1) : ℕ) : E)⁻¹ • (κ x - x) ∈ stdAt E n P) :
    ∀ x ∈ LocE.lamY P q n c ex, (q : E)⁻¹ • ((h⁻¹ * extE c κ * h) x - x) ∈ LocE.lamY P q n c ex := by sorry
