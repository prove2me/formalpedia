-- Prove2me | Theorems.hex_f7.hex_62.Thm_GlobalTheory_Mem_LevFin_stab_of_cong
-- name    : GlobalTheory.Mem.LevFin.stab_of_cong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:51:59.410256+00:00
-- url     : https://prove2.me/theorems/f76208ad-a1b3-5e74-990a-070f3da13077
-- title:
--   Lev Fin: stab of cong
-- statement:
--   The Lev Fin construction uses the stab of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L104-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L104-L113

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
omit [StarRing E]

theorem GlobalTheory.Mem.LevFin.stab_of_cong {N q : ℕ} (hq : (q : E) ≠ 0) (L : Submodule (𝓞 E) (Sp E N)) (g : Sp E N ≃ₗ[E] Sp E N)
    (h1 : ∀ x ∈ L, (q : E)⁻¹ • (g x - x) ∈ L) (h2 : ∀ x ∈ L, (q : E)⁻¹ • (g⁻¹ x - x) ∈ L) : g ∈ stabL E N L := by sorry
